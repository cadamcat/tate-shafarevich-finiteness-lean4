-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Ticket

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
variable (z : Playhouse)

lemma nv : 1 ≺ₐ[Ceiling.v] (z.n : ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 := Scale.v Ceiling
                                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                             let q6 := Tropic.Step.one q5
                                             have q7 := @Iff.mp _ (¬Tropic.Cmp q5 q2 (hnatCast (high z).T) q6) (@Iff.refl _) (@And.left _ _ (@Settings.bounds _))
                                             have q9 := fun (q3 : (Tropic.Good q5 false false (hnatCast (high z).T ^ 4) :)) => have q8 := (@Iff.mp (Tropic.Good q5 false false (hnatCast (high z).T ^ 4) :) (Tropic.Good q5 false false
                                               (hnatCast (high z).T)) (@Tropic.Step.pow_zero_link q5 _ _ 3 rfl) q3 :); (Tropic.Step.cmp_z _ _ _ _ q7 q8 :)
                                             have q10 := Tropic.spot_intro q5 (({ base := 21, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast (high z).T ^ 4) fun h => hnatCast (n z)) (Tropic.fork q5 2 (fun h => q6) fun h =>
                                               hnatCast (high z).T) } : (Tropic.Basis q5)) :) 2 q6 21 rfl rfl
                                             have q11 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.ofOne _ _ _ q10)
                                             have q14 := @Iff.mp _ (¬Tropic.Cmp q5 q2 (hnatCast (n z)) (hnatCast (high z).T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
                                             have q17 := Tropic.spot_intro q5 (({ base := 21, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast (high z).T ^ 4) fun h => hnatCast (n z)) (Tropic.fork q5 2 (fun h => q6) fun h =>
                                               hnatCast (high z).T) } : (Tropic.Basis q5)) :) 3 (hnatCast (high z).T) 21 rfl rfl
                                             have q18 := Tropic.spot_intro q5 (({ base := 21, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast (high z).T ^ 4) fun h => hnatCast (n z)) (Tropic.fork q5 2 (fun h => q6) fun h =>
                                               hnatCast (high z).T) } : (Tropic.Basis q5)) :) 0 ((hnatCast (high z).T ^ 4 : (Obj.El (fixed ℝ))) :) 21 rfl rfl
                                             have q19 := @Eq.refl (Obj.El (fixed ℝ)) ((hnatCast (high z).T ^ 4 : (Obj.El (fixed ℝ))) :)
                                             have q20 := Tropic.Mag.ofPow _ _ _ _ q17 _ _ q18 _ q19 (Tropic.Step.cmp_z _ _ _ _ q7)
                                             have q21 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q20)
                                             have q22 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (high z).r) (Scale.v (high z).h) q6) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
                                             have q23 := Tropic.Step.cmp_link q5 (Q 400000000) (Scale.v (high z).h) q6 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q22)
                                             have q24 := Tropic.Mag.strong _ _ q2 _ _ _ q10 _ _ q17 q7 q23
                                             have q25 := Tropic.Mag.plus _ _ _ _ q21 _ (Tropic.Mag.times _ _ _ _ q24 4)
                                             have q26 := Tropic.spot_intro q5 (({ base := 21, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast (high z).T ^ 4) fun h => hnatCast (n z)) (Tropic.fork q5 2 (fun h => q6) fun h =>
                                               hnatCast (high z).T) } : (Tropic.Basis q5)) :) 1 (hnatCast (n z)) 21 rfl rfl
                                             have q27 := Tropic.checked q5 (({ base := 21, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast (high z).T ^ 4) fun h => hnatCast (n z)) (Tropic.fork q5 2 (fun h => q6) fun h =>
                                               hnatCast (high z).T) } : (Tropic.Basis q5)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 2)) 3) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))))
                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 3)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))))) (Tropic.Pack.times
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) 4)))) 21 rfl rfl
                                             have q29 := fun (q1 : ¬Much q2 1 (hnatCast (n z))) => have q13 := (fun (q12 : ¬Tropic.Cmp q5 q2 (hnatCast (n z)) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q12) :);
                                               have q15 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 _ 21 rfl rfl) _ _ q10 (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.rootMark q5 q2) :);
                                               have q16 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q11 3) _ q15 :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q26 q14 q9 _ (Tropic.Mag.plus _ _ _ _ q16 _ q25) q27 :);
                                               (Tropic.Mag.finish _ _ q28 :)
                                             exact Classical.byContradiction q29)
lemma np : 0 < (z.n : ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 : (Hy ℝ) := hnatCast (n z)
                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                 have q5 := @Iff.mpr (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@Iff.mp _ _ (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@And.left _ _ (@Settings.on_n _)))
                                 exact Classical.byContradiction (fun (q1 : ¬0 < q2) => q1 q5))

lemma coeff_eq : z.coeff = z.K0 / 100000000 := by (suffices q0 : ∀ (P : Production), Scenery.coeff P.toScenery = P.K0 / Nat.cast (nat_lit 100000000) from (by
                                                      set_option backward.isDefEq.respectTransparency false in
                                                      have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99999998)
                                                      have q9 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (K0 z) 100000000
                                                      have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q20 := (fun (q4 : Reidx q1)
                                                        (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i))
                                                        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (coeff._proof_1 z) _ q6 :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
                                                        (sceneOf._proof_1 z.p) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q4.run i)).toScenery)
                                                        (@Transfer.Prog.models_empty q4.stage) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_4 (sceneOf z.p)) _ q12 :); have q14 := (Transfer.Prog.models_push _
                                                        (fun ρ => ℝ) (fixed ℝ) _ (K0 z) _ (fun i => (q2 (q4.run i)).K0) (@Transfer.Prog.models_empty q4.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                        (fixed ℝ) _ 100000000 _ (fun i => Nat.cast 100000000) q14 (@Transfer.tr_std q4.stage ℝ (Nat.cast 100000000)) :); have q16 := (Transfer.tr_eq _ _ (coeff z) _ _ _ q7
                                                        (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q15) :); have q18 := (fun (q17 : ShelfModel.Sample) => q0 (q2 (q4.run q17)) :); (Transfer.doneBase q4.stage _
                                                        (Transfer.finish _ _ q16 q18) :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q20 :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q22 :)
                                                      exact Transfer.doneClose _ _ q24); intro P); rfl
lemma coefficient : z.coeff ≼ 1 := by (set_option backward.isDefEq.respectTransparency false in
                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                       let q6 := Tropic.Step.one q5
                                       have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                       let q10 := Tropic.Step.two q5
                                       let q11 := (high z).K0
                                       have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99999998)
                                       have q13 := Tropic.Op.flipMul q5 q11 (Tropic.Op.inv q5 100000000) (K0 z / 100000000) (Tropic.Op.divRow q5 q11 100000000)
                                       have q14 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 100000000)
                                       have q15 := Tropic.spot_intro q5 ({ base := 600000003, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => coeff z) (Tropic.fork q5 2 (fun h => q11) (Tropic.fork q5 3 (fun h =>
                                         K0 z / 100000000) fun h => Tropic.Op.sub q5 (coeff z) (K0 z / 100000000))) }) 3 (K0 z / 100000000) 600000003 rfl rfl
                                       have q16 := Tropic.spot_intro q5 ({ base := 600000003, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => coeff z) (Tropic.fork q5 2 (fun h => q11) (Tropic.fork q5 3 (fun h =>
                                         K0 z / 100000000) fun h => Tropic.Op.sub q5 (coeff z) (K0 z / 100000000))) }) 2 q11 600000003 rfl rfl
                                       have q17 := Tropic.Lin.rscale _ _ _ _ q15 _ _ q16 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q13 q14)
                                       have q18 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 600000003 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro q5 _ 1 _ 600000003 rfl rfl)
                                         (@Tropic.Op.subRow q5 _ _))) 100000000
                                       have q19 := Tropic.Lin.ofZero _ _ false (coeff z) _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
                                       have q20 := Tropic.spot_intro q5 ({ base := 600000003, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => coeff z) (Tropic.fork q5 2 (fun h => q11) (Tropic.fork q5 3 (fun h =>
                                         K0 z / 100000000) fun h => Tropic.Op.sub q5 (coeff z) (K0 z / 100000000))) }) 4 (Tropic.Op.sub q5 (coeff z) (K0 z / 100000000)) 600000003 rfl rfl
                                       have q21 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (coeff z) (K0 z / 100000000))) (Tropic.Op.eqSub q5 (coeff z) (K0 z / 100000000)) (coeff_eq z)
                                       have q22 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 600000003 4)) (Tropic.Lin.ofGood _ _ _ (coeff z) _ _ _ q20 q21) 100000000
                                       have q27 := Tropic.spot_intro q5 ({ base := 600000003, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => coeff z) (Tropic.fork q5 2 (fun h => q11) (Tropic.fork q5 3 (fun h =>
                                         K0 z / 100000000) fun h => Tropic.Op.sub q5 (coeff z) (K0 z / 100000000))) }) 0 q6 600000003 rfl rfl
                                       have q28 := And.right (Ambient.bound_K0 ((high z).toAmbient))
                                       have q31 := Tropic.spot_intro q5 ({ base := 600000003, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => coeff z) (Tropic.fork q5 2 (fun h => q11) (Tropic.fork q5 3 (fun h =>
                                         K0 z / 100000000) fun h => Tropic.Op.sub q5 (coeff z) (K0 z / 100000000))) }) 1 (coeff z) 600000003 rfl rfl
                                       have q32 := Tropic.checked q5 ({ base := 600000003, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => coeff z) (Tropic.fork q5 2 (fun h => q11) (Tropic.fork q5 3 (fun h =>
                                         K0 z / 100000000) fun h => Tropic.Op.sub q5 (coeff z) (K0 z / 100000000))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 600000003 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 600000003 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 600000003 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 600000003 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 600000003 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 600000003 1)))))) 600000003 rfl rfl
                                       have q34 := fun (q1 : ¬Grow 2 (coeff z) 1) => have q25 := (fun (q9 : ¬Tropic.Cmp q5 q10 (coeff z) q11) => have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 600000003 2))
                                         (Tropic.Lin.ofSmall _ _ false _ false _ _ q16 q9) _ q22 :); (Tropic.Lin.finish q5 ({ base := 600000003, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => coeff z) (Tropic.fork q5 2
                                         (fun h => q11) (Tropic.fork q5 3 (fun h => K0 z / 100000000) fun h => Tropic.Op.sub q5 (coeff z) (K0 z / 100000000))) }) false (coeff z) false (Tropic.Pack.spot (Nat.pow 600000003 1))
                                         (@Tropic.spot_intro q5 _ 1 _ 600000003 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 600000003 3)) 100000000) (Tropic.Pack.swap
                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 600000003 2)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 600000003 4)) (Tropic.Pack.spot
                                         (Nat.pow 600000003 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 600000003 1))))) 100000000)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 600000003 2)) (Tropic.Pack.times (Tropic.Pack.spot
                                         (Nat.pow 600000003 4)) 100000000))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q23) 99999999 (@Tropic.checked q5 _ _ 600000003 rfl rfl) (Tropic.Step.cmp_z q5 q10 (coeff z) q6 q1) :) :);
                                         have q26 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) (Tropic.Step.cmp_z q5 q10 (coeff z) q6 q1) :); have q29 := (Tropic.Mag.weak _ _ _ q10 _ _ q16 _ _ q27 q28 q26
                                         (Tropic.Mag.rootMark q5 q10) :); have q30 := (Tropic.Mag.plus _ _ _ _ q29 _ (@Tropic.Mag.weak q5 _ q10 q10 _ _ (@Tropic.spot_intro q5 _ 1 _ 600000003 rfl rfl) q11 _ q16
                                         (Classical.byContradiction q25) (Tropic.Step.cmp_z q5 q10 (coeff z) q6 q1) (Tropic.Mag.rootMark q5 q10)) :); have q33 := (Tropic.Mag.forceOut _ _ _ q10 _ _ q27 _ _ q31 q1 q8 _ q30 q32 :);
                                         (Tropic.Mag.finish _ _ q33 :)
                                       exact Classical.byContradiction q34)

variable (s : Slot)

lemma order_pos : 0 < s.m z.n := by
  have m : (0 : ℝˢ) < s.m z.n := by (set_option backward.isDefEq.respectTransparency false in
                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                     let q6 : (Hy ℝ) := hnatCast (n z)
                                     let q7 := q6 * Slot.t s
                                     have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q7 (hnatCast (Slot.m s (n z)))) (Tropic.fork q4 1 (fun h => hnatCast (Slot.m s (n z))) fun h => q7) }) 1
                                       (hnatCast (Slot.m s (n z))) 7 rfl rfl
                                     have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q7 (hnatCast (Slot.m s (n z)))) (Tropic.fork q4 1 (fun h => hnatCast (Slot.m s (n z))) fun h => q7) }) 0
                                       (Tropic.Op.sub q4 q7 (hnatCast (Slot.m s (n z)))) 7 rfl rfl
                                     have q11 := Tropic.Op.leSub q4 q7 (hnatCast (Slot.m s (n z)))
                                     have q12 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q7 (hnatCast (Slot.m s (n z))))) q11 (@And.left _ _ (@Slot.m_bounds s _))
                                     have q14 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.radd q4 _ _ _ q10 _ _ q8 q7 _ (@Tropic.spot_intro q4 _ 2 q7 7 rfl rfl) (@Tropic.Op.subRow q4 q7 _))
                                     have q16 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (high z).sharp) q6 (hnatCast (high z).T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
                                     let q18 := Tropic.Step.zero q4
                                     have q20 := fun (q17 : Tropic.Good q4 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) (Tropic.Op.ltNot q4 q18 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q4
                                       (Slot.t s) true q17)
                                     have q23 := fun (q21 : ¬Tropic.Good q4 true false q6) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast (high z).n) 0) (¬Tropic.Good q4 true true q6) (Tropic.Op.ltNot q4 q18 q6) (@And.left _ _ (@Settings.on_n _))
                                       (Tropic.Step.sign_cover _ _ q21)
                                     have q26 := fun (q24 : ¬Tropic.Good q4 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) (Tropic.Op.ltNot q4 q18 (Slot.t s)) (Slot.t_pos s)
                                       (Tropic.Step.sign_cover _ _ q24)
                                     have q27 := Tropic.Step.prod_sign q4 q6 (Slot.t s) q7 rfl false false (Classical.byContradiction q23) (Classical.byContradiction q26)
                                     have q29 := fun (q15 : Tropic.Good q4 true true q7) => Tropic.Step.prod_nz q4 q6 (Slot.t s) q7 rfl (Tropic.Step.cmp_z _ _ _ _ q16) q20 (Tropic.Step.sign_zero _ _ q27 q15)
                                     have q31 := fun (q1 : @Not (@LT.lt (Obj.El (fixed ℝ)) _ 0 (hnatCast (Slot.m s (n z))))) => have q5 := (fun (q2 : ¬Tropic.Good q4 true true (hnatCast (Slot.m s (n z)))) => q1 (@Iff.mpr _ _
                                       (@Tropic.Op.ltNot q4 _ _) q2) :); have q9 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q8 (Classical.byContradiction q5) :); have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 7 1))) q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q10 q12) :);
                                       (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q7 (hnatCast (Slot.m s (n z)))) (Tropic.fork q4 1 (fun h => hnatCast (Slot.m s (n z))) fun h =>
                                          q7) }) true q7 true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot
                                          (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))))
                                          (Tropic.Lin.plus _ _ _ _ _ q14 _ q13) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q29 :)
                                     exact Classical.byContradiction q31)
  (suffices q0 : ∀ (x4 : Stamp), ∀ (capture : Production), (@LT.lt ℝ _ 0 (Nat.cast (Stamp.m x4 capture.dial.n))) → @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (Stamp.m x4 capture.dial.n) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := Slot.m s (n z)
      have q37 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q35 := (fun
        (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q33 := (fun (q4 : ShelfModel.Sample → Production)
        (q5 : Rep q1 z.p q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
        (sceneOf._proof_1 z.p) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q4 i).toScenery) (@Transfer.Prog.models_empty q1) q10 :);
        have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 (sceneOf z.p)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n z) _ (fun i => (q4 i).dial.n) q8 q12 :);
        have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 s (n z)) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => Stamp.m (q2 i) (q4 i).dial.n)
        (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q7) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q7) _ (fun i =>
        Nat.cast (Stamp.m (q2 i) (q4 i).dial.n)) q6 q16 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q17 :); have q32 := (fun (q19 : Reidx q1) (q20 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (Stamp.m (q2
        (q19.run i)) (q4 (q19.run i)).dial.n))) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q19.stage) (@Transfer.tr_std q19.stage ℕ 0) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q2 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q3 q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Scenery)
        (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q4 (q19.run i)).toScenery) (@Transfer.Prog.models_empty q19.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q19.stage) (@Rep.reidx q1 _ _ z.p q4 q5 q19))) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 (sceneOf z.p)) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (n z) _ (fun i => (q4 (q19.run i)).dial.n) q22 q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 s (n z)) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i =>
        Stamp.m (q2 (q19.run i)) (q4 (q19.run i)).dial.n) q21 q26 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q27 :); have q30 := (fun (q29 : ShelfModel.Sample) => q0 _ _ (q20 q29) :);
        (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q28 q30) :) :); (Transfer.dischargeProof _ _ _ m _ q18 q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q33 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q35 :)
      exact Transfer.doneClose _ _ q37); clear s order_pos m; intro s capture m); exact_mod_cast m

def dep := (s.m z.n : ℝˢ) / z.n

lemma dep_eq : dep z s =ₐ[Ceiling.v] s.t := by
  have m := s.m_bounds z.n
  have a : s.t ≤ dep z s := (le_div_iff₀' z.np).mpr m.1
  have b := (div_le_div_of_nonneg_right m.2.le z.np.le)
  rw [add_div,mul_div_cancel_left₀ _ z.np.ne'] at b
  change dep z s ≤ _ at b
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.v Ceiling
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Op.inv q4 (hnatCast (n z))
   let q6 := Tropic.Op.sub q4 (dep z s) (Slot.t s + 1 / hnatCast (n z))
   let q7 := Tropic.Step.one q4
   let q8 := dep z s - Slot.t s
   let q9 : (Tropic.Basis q4) := { base := 29, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Slot.t s) (dep z s)) (Tropic.fork q4 1 (fun h => dep z s) fun h => Slot.t s)) (Tropic.fork q4 3 (fun h =>
                                     1 / hnatCast (n z)) (Tropic.fork q4 4 (fun h => q5) fun h => Slot.t s + 1 / hnatCast (n z)))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => q6) (Tropic.fork q4 7 (fun h => hnatCast (high z).T ^ 4)
     fun h => hnatCast (n z))) (Tropic.fork q4 9 (fun h => q7) (Tropic.fork q4 10 (fun h => q8) fun h => hnatCast (high z).T))) }
   have q10 := Tropic.spot_intro q4 q9 3 (1 / hnatCast (n z)) 29 rfl rfl
   have q11 := Tropic.Op.scaleMul _ _ _ (1 / hnatCast (n z)) _ _ (Tropic.Op.divRow q4 q7 (hnatCast (n z))) (Tropic.Op.oneRow q4)
   have q12 := Tropic.Lin.rscale _ _ _ _ q10 _ _ (Tropic.spot_intro q4 q9 4 q5 29 rfl rfl) _ _ q11
   have q13 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q9 0 _ 29 rfl rfl) _ _ (Tropic.spot_intro q4 q9 1 (dep z s) 29 rfl rfl) _ _ (Tropic.spot_intro q4 q9 2 (Slot.t s) 29 rfl rfl) (Tropic.Op.subRow q4 (Slot.t s) (dep z s))
   have q14 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzNeg _ _ _ q12)
   have q15 := Tropic.Lin.rzPlus _ _ _ q14 _ (@Tropic.Lin.rzPlus q4 q9 _ (@Tropic.Lin.radd q4 q9 _ _ (Tropic.spot_intro q4 q9 2 (Slot.t s) 29 rfl rfl) _ _ q10 _ _ (@Tropic.spot_intro q4 q9 5 _ 29 rfl rfl) rfl) _ (@Tropic.Lin.radd q4 q9 q6 _
     (@Tropic.spot_intro q4 q9 6 q6 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q9 5 _ 29 rfl rfl) _ _ (Tropic.spot_intro q4 q9 1 (dep z s) 29 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
   let q17 := Tropic.Step.two q4
   have q18 := Tropic.spot_intro q4 q9 8 (hnatCast (n z)) 29 rfl rfl
   have q20 := @Iff.mp _ (¬Tropic.Cmp q4 q2 (hnatCast (high z).T) q7) (@Iff.refl _) (@And.left _ _ (@Settings.bounds _))
   have q22 := fun (q19 : (Tropic.Good q4 false false (hnatCast (high z).T ^ 4) :)) => have q21 := (@Iff.mp (Tropic.Good q4 false false (hnatCast (high z).T ^ 4) :) (Tropic.Good q4 false false (hnatCast (high z).T))
     (@Tropic.Step.pow_zero_link q4 _ _ 3 rfl) q19 :); (Tropic.Step.cmp_z _ _ _ _ q20 q21 :)
   have q23 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q9 9 q7 29 rfl rfl)
   have q24 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q2 _ q23) 5
   have q27 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (high z).r) (Scale.v (high z).h) q7) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
   have q28 := Tropic.Step.cmp_link q4 (Q 400000000) (Scale.v (high z).h) q7 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q27)
   have q30 := @Iff.mp _ (¬Tropic.Cmp q4 q2 (hnatCast (n z)) (hnatCast (high z).T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
   have q31 := Tropic.Mag.ofInv _ _ _ _ q18 _ _ (Tropic.spot_intro q4 q9 4 q5 29 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q30)
   have q32 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q31)
   have q34 := Tropic.Mag.ofUnit _ _ q2 _ (@Tropic.Mag.negUnit q4 q9 _ (@Tropic.Mag.ofPow q4 q9 _ _ (@Tropic.spot_intro q4 q9 11 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q9 7 _ 29 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q4 q2 _ q7 q20)))
   have q35 := Tropic.Mag.plus _ _ _ _ q34 _ (@Tropic.Mag.times q4 q9 q2 _ (@Tropic.Mag.strong q4 q9 q2 q2 q7 _ (Tropic.spot_intro q4 q9 9 q7 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q9 11 _ 29 rfl rfl) q20 q28) 4)
   have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q9 _ (@Tropic.Lin.radd q4 q9 _ _ (Tropic.spot_intro q4 q9 2 (Slot.t s) 29 rfl rfl) _ _ q10 _ _ (@Tropic.spot_intro q4 q9 5 _ 29 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q4 q9 _
     (@Tropic.Lin.radd q4 q9 q6 _ (Tropic.spot_intro q4 q9 6 q6 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q9 5 _ 29 rfl rfl) _ _ (Tropic.spot_intro q4 q9 1 (dep z s) 29 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
   have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q9 _ (@Tropic.Lin.radd q4 q9 q8 _ (Tropic.spot_intro q4 q9 10 q8 29 rfl rfl) _ _ (Tropic.spot_intro q4 q9 2 (Slot.t s) 29 rfl rfl) _ _ (Tropic.spot_intro q4 q9 1
     (dep z s) 29 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _ q12) _ q37
   have q59 := Tropic.spot_intro q4 q9 0 (Tropic.Op.sub q4 (Slot.t s) (dep z s)) 29 rfl rfl
   have q60 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Slot.t s) (dep z s))) (Tropic.Op.leSub q4 (Slot.t s) (dep z s)) a
   have q68 := fun (q1 : ¬AlmostEq q2 (dep z s) (Slot.t s)) => have q26 := (fun (q25 : ¬Tropic.Cmp q4 q2 q7 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q9 9 q7 29 rfl rfl) _ _ (Tropic.spot_intro q4 q9 10 q8 29 rfl rfl) (Classical.byContradiction q26) q28 (Tropic.Mag.rootMark q4 q2) :); have q33 := (Tropic.Mag.plus _ _ _ _ q24 _
     (Tropic.Mag.plus _ _ _ _ q29 _ q32) :); have q40 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q28 :); have q45 := (fun (q39 : Tropic.Cmp q4 q17 q8 q5) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q9 10 q8 29 rfl rfl) _ _ (Tropic.spot_intro q4 q9 4 q5 29 rfl rfl) q39 q40 (Tropic.Mag.twoMark q4 q2) :); have q42 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q9 q2 _ (@Tropic.Mag.strong q4 q9 q2 q2 q7 _
     (Tropic.spot_intro q4 q9 9 q7 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q9 11 _ 29 rfl rfl) q20 q28) 4) _ q41 :); have q43 := (Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.plus _ _ _ _ q34 _ q42) :);
     have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 q9 7 _ 29 rfl rfl) _ _ q18 q30 q22 _ q43 (@Tropic.checked q4 q9 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q44 :) :);
     have q46 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q9 4 q5 29 rfl rfl) q45 :); have q51 := (fun (q36 : ¬Tropic.Cmp q4 q17 q8 q6) => have q47 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q4 q9 6 q6 29 rfl rfl) q36 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 4)) q46 (Tropic.Pack.spot (Nat.pow 29 6)) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ false q8 _ q38) _ q48 :); (Tropic.Lin.finish q4 q9 false q8 false (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.spot_intro q4 q9 10 q8 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 3)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 4)) 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 6)))) q49 0 (@Tropic.checked q4 q9 _ 29 rfl rfl) q40 :) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q9 10 q8 29 rfl rfl) _ _
     (Tropic.spot_intro q4 q9 6 q6 29 rfl rfl) (Classical.byContradiction q51) q40 (Tropic.Mag.twoMark q4 q2) :); have q53 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) q40 :); have q57 := (fun
     (q16 : Tropic.Cmp q4 q17 q6 q5) => have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q9 6 q6 29 rfl rfl) _ _ (Tropic.spot_intro q4 q9 4 q5 29 rfl rfl) q16 q53 (Tropic.Mag.twoMark q4 q2) :);
     have q55 := (Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.plus _ _ _ _ q52 _ q54) :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 q9 7 _ 29 rfl rfl) _ _ q18 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
     (@Settings.bounds _))) q22 _ (Tropic.Mag.plus _ _ _ _ q33 _ q55) (@Tropic.checked q4 q9 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q56 :) :); have q58 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q4 q9 4 q5 29 rfl rfl) q57 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q59 q60) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 4))) q58 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q15) _ q61 :); have q66 := (fun (q63 : Tropic.Good q4 true false q6) => have q64 := (Tropic.Step.sign_zero _ _ q63 (@Iff.mp _ _
     (@Tropic.Op.leSub q4 _ _) b) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) q40 q64 :) :);
     (Tropic.Lin.finish q4 q9 true q6 false (Tropic.Pack.spot (Nat.pow 29 6)) (@Tropic.spot_intro _ _ 6 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 3)) 1) (Tropic.Pack.swap
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 4)) 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) q62 0 (@Tropic.checked q4 q9 _ 29 rfl rfl) q66 :)
   exact Classical.byContradiction q68)

variable [z.OffBook]

lemma wax : 1 ≤ z.fader ∧ Ceiling.Tiny (z.fader^6 / z.n) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := fader z
   let q3 := q2 ^ 6
   let q4 := q3 / hnatCast (n z)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (high z).r) (Scale.v (high z).h) q7) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
   have q9 := Tropic.Step.cmp_link q6 (Q 400000000) (Scale.v (high z).h) q7 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
   let q10 := Ej 75
   let q11 := Q 510000000
   let q12 := Tropic.Op.sub q6 (Ej 0) q10
   let q13 := Tropic.Op.sub q6 q7 q2
   let q14 := Q 700000000
   let q15 : (Tropic.Basis q6) := { base := 73, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q10) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 50)) (Tropic.fork q6 3 (fun h =>
                                      Ej 50) fun h => q11))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => Tropic.Op.sub q6 (Ej 0) q11) (Tropic.fork q6 6 (fun h => Ej 0) fun h => Tropic.Op.sub q6 (Ej 0) (Ej 50))) (Tropic.fork q6 8 (fun h =>
                                      q12) (Tropic.fork q6 9 (fun h => Tropic.Op.sub q6 q2 q10) fun h => q2)))) (Tropic.fork q6 16 (Tropic.fork q6 13 (Tropic.fork q6 11 (fun h => q13) (Tropic.fork q6 12 (fun h => q14) fun h => q3))
     (Tropic.fork q6 14 (fun h => hnatCast (n z)) (Tropic.fork q6 15 (fun h => Tropic.Op.inv q6 (hnatCast (n z))) fun h => q4))) (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => hnatCast (high z).T) (Tropic.fork q6 18 (fun h => hnatCast
     (high z).T ^ 4) fun h => Tropic.Step.cost q6 q10)) (Tropic.fork q6 20 (fun h => Q 510000001) (Tropic.fork q6 21 (fun h => Tropic.Step.cost q6 (Q 510000001)) fun h => Tropic.Op.sub q6 (hnatCast (high z).T) q14)))) }
   have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q15 0 q7 73 rfl rfl)
   have q17 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q15 2 _ 73 rfl rfl) (Tropic.Mag.rootMark q6 (Ej 50))
   have q18 := Tropic.Mag.ofUnit q6 q15 (Ej 50) (Tropic.Pack.spot (Nat.pow 73 0)) q16
   have q19 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
   have q20 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 50) q7) (@Iff.refl _) q19
   let q21 := Tropic.Step.two q6
   have q22 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q6 q15 3 (Ej 50) 73 rfl rfl) _ _ (@Tropic.spot_intro q6 q15 2 _ 73 rfl rfl) (Tropic.Step.cost_lb q6 (Ej 50)) (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Mag.twoMark q6 (Ej 50))
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 5 _ 73 rfl rfl) q11 _ (Tropic.spot_intro q6 q15 4 q11 73 rfl rfl) _ _ (@Tropic.spot_intro q6 q15 6 _ 73 rfl rfl)
     (@Tropic.Op.subRow q6 _ q11))) _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 7 _ 73 rfl rfl) _ _ (Tropic.spot_intro q6 q15 3 (Ej 50) 73 rfl rfl) _ _ (@Tropic.spot_intro q6 q15 6 _ 73 rfl rfl) (@Tropic.Op.subRow q6 _ _))
   have q27 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 (Ej 0) q11)) (Tropic.Op.eqSub q6 (Ej 0) q11) (And.left (And.right (Ej_trigger 0)))
   have q28 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q6 q15 5 _ 73 rfl rfl) (Tropic.Step.of_zero _ _ false q27)
   have q29 := Tropic.spot_intro q6 q15 7 (Tropic.Op.sub q6 (Ej 0) (Ej 50)) 73 rfl rfl
   have q30 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Ej 0) (Ej 50))) (Tropic.Op.leSub q6 (Ej 0) (Ej 50)) (@And.left _ _ (@Ej_trigger _))
   have q31 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 73 5)) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 7))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q29 q30)
   have q33 := fun (q23 : ¬Tropic.Promo q6 true q11 (Ej 50)) => have q25 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q15 3 (Ej 50) 73 rfl rfl) q23 :); have q26 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q11 _ q24) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 3))) q25 :);
     (Tropic.Lin.finish q6 q15 true q11 true (Tropic.Pack.spot (Nat.pow 73 4)) (Tropic.spot_intro q6 q15 4 q11 73 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 73 5)) (Tropic.Pack.spot (Nat.pow 73 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 7)) (Tropic.Pack.spot (Nat.pow 73 3)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 6))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 7)))))
        (Tropic.Lin.plus _ _ _ _ _ q26 _ q31) 0 (@Tropic.checked q6 q15 _ 73 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q11) (@And.left _ _ (@Q_large _))) :)
   have q34 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q33)
   have q35 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 510000000 rfl
   have q36 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 400000000) q11 q7) (@Iff.refl _) (Q_gap q35)
   have q37 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q6 q15 4 q11 73 rfl rfl) _ _ (Tropic.spot_intro q6 q15 3 (Ej 50) 73 rfl rfl) q34 (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.twoMark q6 (Ej 50))
   have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q12 _ (@Tropic.spot_intro q6 q15 8 q12 73 rfl rfl) q10 _ (Tropic.spot_intro q6 q15 1 q10 73 rfl rfl) _ _ (@Tropic.spot_intro q6 q15 6 _ 73 rfl rfl)
     (@Tropic.Op.subRow q6 _ q10))) _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 5 _ 73 rfl rfl) q11 _ (Tropic.spot_intro q6 q15 4 q11 73 rfl rfl) _ _ (@Tropic.spot_intro q6 q15 6 _ 73 rfl rfl) (@Tropic.Op.subRow q6 _ q11))
   have q42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q15 8 q12 73 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q10 73 rfl rfl) _ _ (Tropic.spot_intro q6 q15 6 (Ej 0) 73 rfl rfl) (Tropic.Op.subRow q6 (Ej 0) q10)
   have q43 := Tropic.Lin.rzPlus _ _ _ q42 _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 5 _ 73 rfl rfl) q11 _ (Tropic.spot_intro q6 q15 4 q11 73 rfl rfl) _ _ (Tropic.spot_intro q6 q15 6
     (Ej 0) 73 rfl rfl) (@Tropic.Op.subRow q6 _ q11)))
   have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 9 _ 73 rfl rfl) q10 _ (Tropic.spot_intro q6 q15 1 q10 73 rfl rfl) q2 _ (Tropic.spot_intro q6 q15 10 q2 73 rfl rfl)
     (@Tropic.Op.subRow q6 q2 q10))) _ q43
   have q47 := Tropic.spot_intro q6 q15 9 (Tropic.Op.sub q6 q2 q10) 73 rfl rfl
   have q48 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 q10) (@fader_eq z qi1))
   have q51 := fun (q49 : ¬Tropic.Good q6 true false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q49)
   have q52 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q15 4 q11 73 rfl rfl) (Classical.byContradiction q51)
   have q53 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 73 4)) q52 (Tropic.Pack.spot (Nat.pow 73 5)) (@Tropic.Lin.ofGood q6 q15 _ q12 _ _ _ (@Tropic.spot_intro q6 q15 5 _ 73 rfl rfl) (Tropic.Step.of_zero _ _ false q27))
   have q54 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 73 9)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q47 q48) _ q53
   have q56 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 50) 75 rfl)
   have q57 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 50) q10 q7) (@Iff.refl _) q56
   let q66 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Q 510000001) (Scale.v Ceiling)) q10
   have q67 := Tropic.spot_intro q6 q15 14 (hnatCast (n z)) 73 rfl rfl
   have q68 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v Ceiling) (hnatCast (n z)) (hnatCast (high z).T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
   have q69 := Tropic.Mag.ofInv _ _ _ _ q67 _ _ (@Tropic.spot_intro q6 q15 15 _ 73 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q68)
   have q70 := Tropic.Mag.ofUnit _ _ q66 _ (Tropic.Mag.negUnit _ _ _ q69)
   have q78 := fun (q76 : Tropic.Good q6 false false (Tropic.Op.inv q6 (hnatCast (n z)))) => Tropic.Step.cmp_z _ _ _ _ q68 (@Iff.mp _ _ (@Tropic.Step.inv_good q6 _ _ rfl _ _) q76)
   have q83 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q13 _ (@Tropic.spot_intro q6 q15 11 q13 73 rfl rfl) q2 _ (Tropic.spot_intro q6 q15 10 q2 73 rfl rfl) q7 _ (Tropic.spot_intro q6 q15 0 q7 73 rfl rfl)
     (@Tropic.Op.subRow q6 q7 q2))) _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 _ _ q47 q10 _ (Tropic.spot_intro q6 q15 1 q10 73 rfl rfl) q2 _ (Tropic.spot_intro q6 q15 10 q2 73 rfl rfl) (@Tropic.Op.subRow q6 q2 q10)))
   have q84 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q83 _ q43)
   have q98 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q66 _ q10 (@Tropic.Mag.rootMark q6 q66))
   have q100 := Tropic.spot_intro q6 q15 17 (hnatCast (high z).T) 73 rfl rfl
   have q101 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v Ceiling) (hnatCast (high z).T) q7) (@Iff.refl _) (@And.left _ _ (@Settings.bounds _))
   have q102 := Tropic.Mag.ofPow _ _ _ _ q100 _ _ (@Tropic.spot_intro q6 q15 18 _ 73 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q101)
   have q103 := Tropic.Mag.ofUnit _ _ q66 _ (Tropic.Mag.negUnit _ _ _ q102)
   have q107 := fun (q105 : (Tropic.Good q6 false false (hnatCast (high z).T ^ 4) :)) => Tropic.Step.cmp_z _ _ _ _ q101 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ _ 3 rfl) q105)
   have q108 := Tropic.Mag.strong _ _ q66 _ _ _ (@Tropic.spot_intro q6 q15 18 _ 73 rfl rfl) _ _ q67 q68 q107
   have q109 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q15 19 _ 73 rfl rfl) (@Tropic.Mag.rightMark q6 q66 _ q10 (@Tropic.Mag.rootMark q6 q66))
   have q110 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q109 6) _ (@Tropic.Mag.times q6 q15 q66 _ (@Tropic.Mag.weak q6 q15 q66 q21 q10 _ (Tropic.spot_intro q6 q15 1 q10 73 rfl rfl) _ _ (@Tropic.spot_intro q6 q15 19 _ 73 rfl rfl)
     (@Tropic.Step.cost_lb q6 q10) (Tropic.Step.cmp_z _ _ _ _ q57) (@Tropic.Mag.twoMark q6 q66)) 6)
   have q111 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 700000000 rfl
   have q112 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 510000001) q14 q7) (@Iff.refl _) (Q_gap q111)
   have q113 := Tropic.Mag.strong _ _ q66 _ _ _ (Tropic.spot_intro q6 q15 0 q7 73 rfl rfl) _ _ (Tropic.spot_intro q6 q15 12 q14 73 rfl rfl) q112 q9
   have q115 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 22 _ 73 rfl rfl) q14 _ (Tropic.spot_intro q6 q15 12 q14 73 rfl rfl) _ _ q100 (@Tropic.Op.subRow q6 _ q14)))
   have q116 := Tropic.spot_intro q6 q15 22 (Tropic.Op.sub q6 (hnatCast (high z).T) q14) 73 rfl rfl
   have q117 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q14) (@QN_cast _))
   have q120 := fun (q114 : ¬Tropic.Cmp q6 q21 q14 (hnatCast (high z).T)) => have q118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 17))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q100 q114) (Tropic.Pack.spot
     (Nat.pow 73 22)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q116 q117) :); (Tropic.Lin.finish q6 q15 true q14 true (Tropic.Pack.spot (Nat.pow 73 12)) (Tropic.spot_intro q6 q15 12 q14 73 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 22)) (Tropic.Pack.spot (Nat.pow 73 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 17)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 17))) (Tropic.Pack.spot (Nat.pow 73 22)))) (Tropic.Lin.plus _ _ _ _ _ q115 _ q118) 0
                                                                           (@Tropic.checked q6 q15 _ 73 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q14) (@And.left _ _ (@Q_large _))) :)
   have q121 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 12 q14 73 rfl rfl) _ _ q100 (Classical.byContradiction q120) (Tropic.Step.cmp_z _ _ _ _ q112) (Tropic.Mag.twoMark q6 q66)
   have q124 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 q10) (@fader_eq z qi1))
   have q135 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 73 0)) 5) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 73 10)) 6) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 13)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 73 14)) (Tropic.Pack.spot (Nat.pow 73 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 13)) (Tropic.Pack.spot (Nat.pow 73 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 73 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 0)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 73 17)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 18)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 18))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 19))) 6) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 1)))) 6)))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 0)))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 73 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 12)))) 4) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 10)))) 6)))))) 73 rfl rfl
   have q141 := Tropic.spot_intro q6 q15 20 (Q 510000001) 73 rfl rfl
   have q142 := @Iff.mp _ (¬Tropic.Cmp q6 q10 (Q 510000001) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Ej_trigger _)))
   have q143 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q66 _ q10 (@Tropic.Mag.rootMark q6 q66))
   have q144 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q15 21 _ 73 rfl rfl) q143
   have q145 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 510000001 rfl
   have q146 := @Iff.mp _ (¬Tropic.Cmp q6 q11 (Q 510000001) q7) (@Iff.refl _) (Q_gap q145)
   have q147 := Tropic.Mag.weak _ _ _ q21 _ _ q141 _ _ (@Tropic.spot_intro q6 q15 21 _ 73 rfl rfl) (Tropic.Step.cost_lb q6 (Q 510000001)) (Tropic.Step.cmp_z _ _ _ _ q146) (Tropic.Mag.twoMark q6 q66)
   have q148 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q66 _ q16) _ (Tropic.Mag.plus _ _ _ _ q144 _ q147)
   have q149 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q7 73 rfl rfl) _ _ q141 q142 q9 _ q148 (@Tropic.checked q6 q15 _ 73 rfl rfl)
   have q155 := Tropic.spot_intro q6 q15 5 (Tropic.Op.sub q6 (Ej 0) q11) 73 rfl rfl
   have q156 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q155 (Tropic.Step.of_zero _ _ true q27)
   have q159 := @Iff.mp _ (Tropic.Good q6 true true q12) (Tropic.Op.leSub q6 (Ej 0) q10) (@And.left _ _ (@Ej_trigger _))
   have q160 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q6 q15 8 q12 73 rfl rfl) q159
   have q161 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 8))) q160 (Tropic.Pack.spot (Nat.pow 73 5)) q28
   have q165 := fun (q158 : ¬Tropic.Promo q6 true q11 q10) => have q162 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q15 1 q10 73 rfl rfl) q158 :); have q163 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q6 q15 _ q11 _ q43) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 1))) q162 :);
     (Tropic.Lin.finish q6 q15 true q11 true (Tropic.Pack.spot (Nat.pow 73 4)) (Tropic.spot_intro q6 q15 4 q11 73 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 73 8)) (Tropic.Pack.spot (Nat.pow 73 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 5)) (Tropic.Pack.spot (Nat.pow 73 4)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 8))) (Tropic.Pack.spot (Nat.pow 73 5))))
        (Tropic.Lin.plus _ _ _ _ _ q163 _ q161) 0 (@Tropic.checked q6 q15 _ 73 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (@And.left _ _ (@Q_large _))) :)
   have q166 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q165)
   have q172 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 73 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 1)))))))) 73 rfl rfl
   have q174 := fun (q1 : ¬(1 ≤ q2 ∧ Scale.Tiny Ceiling q4)) => have q151 := (fun (q40 : Tropic.Cmp q6 q21 q10 q12) => have q60 := (fun (q55 : Tropic.Good q6 true false q12) => have q58 := (Tropic.Step.sign_zero _ _ q55 (@Iff.mp _ _
     (@Tropic.Op.leSub q6 _ q10) (@And.left _ _ (@Ej_trigger _))) :); (Tropic.Step.cmp_link _ _ _ _ q40 (Tropic.Step.cmp_z _ _ _ _ q57) q58 :) :); have q62 := (fun (q41 : ¬Tropic.Promo q6 true q12 q2) =>
     have q45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q15 10 q2 73 rfl rfl) q41 :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q44) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 73 10))) q45 :); (Tropic.Lin.finish q6 q15 true q12 false (Tropic.Pack.spot (Nat.pow 73 8)) (Tropic.spot_intro q6 q15 8 q12 73 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 9)) (Tropic.Pack.spot (Nat.pow 73 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 8))
     (Tropic.Pack.spot (Nat.pow 73 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 5)) (Tropic.Pack.spot (Nat.pow 73 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 73 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 9)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 4)) (Tropic.Pack.spot (Nat.pow 73 5)))))
     (Tropic.Lin.plus _ _ _ _ _ q46 _ q54) 0 (@Tropic.checked q6 q15 _ 73 rfl rfl) q60 :) :); have q63 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q62) :); have q64 := (Tropic.Step.cmp_link _ _ _ _ q40
     (Tropic.Step.cmp_z _ _ _ _ q57) :); have q65 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q15 10 q2 73 rfl rfl) _ _ (Tropic.spot_intro q6 q15 13 q3 73 rfl rfl) _ rfl (Tropic.Step.cmp_link _ q21 _ _ q63 q64) :);
     have q71 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q66 _ q65) _ q70 :); have q72 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q15 _ _ (@Tropic.Mag.ofUnit q6 q15 _ _ q16) 5) _ q71 :); have q75 := (fun
     (q73 : Tropic.Good q6 false false q3) => Tropic.Step.cmp_link _ q21 _ _ q63 q64 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q2 q3 5 rfl) q73) :); have q79 := (Tropic.Step.prod_nz q6 q3 (Tropic.Op.inv q6 (hnatCast (n z))) q4
     (Tropic.Op.divRow q6 q3 (hnatCast (n z))) q75 q78 :); have q80 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q15 13 q3 73 rfl rfl) _ _ (@Tropic.spot_intro q6 q15 15 _ 73 rfl rfl) _ _ (Tropic.spot_intro q6 q15 16 q4 73 rfl rfl)
     (Tropic.Op.divRow q6 q3 (hnatCast (n z))) q79 :); have q87 := (fun (q85 : Tropic.Cmp q6 q21 q12 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q6 q15 _ _ q7 _ (Tropic.spot_intro q6 q15 0 q7 73 rfl rfl) q10 _
     (Tropic.spot_intro q6 q15 1 q10 73 rfl rfl) q57 q9 _ (@Tropic.Mag.plus q6 q15 _ _ (@Tropic.Mag.weak q6 q15 _ q21 q10 _ (Tropic.spot_intro q6 q15 1 q10 73 rfl rfl) q12 _ (Tropic.spot_intro q6 q15 8 q12 73 rfl rfl) q40
     (Tropic.Step.cmp_z _ _ _ _ q57) (Tropic.Mag.twoMark q6 (Ej 50))) _ (@Tropic.Mag.weak q6 q15 _ q21 q12 _ (Tropic.spot_intro q6 q15 8 q12 73 rfl rfl) q7 _ (Tropic.spot_intro q6 q15 0 q7 73 rfl rfl) q85 q64 (Tropic.Mag.twoMark q6
     (Ej 50)))) (@Tropic.checked q6 q15 _ 73 rfl rfl)) :); have q88 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q15 0 q7 73 rfl rfl) q87 :); have q93 := (fun (q82 : ¬Tropic.Promo q6 false q12 q13) =>
     have q89 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q15 11 q13 73 rfl rfl) q82 :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 0))) q88 (Tropic.Pack.spot
     (Nat.pow 73 11)) q89 :); have q91 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q84 _ q90) _ q54 :); (Tropic.Lin.finish q6 q15 true q12 false (Tropic.Pack.spot (Nat.pow 73 8)) (Tropic.spot_intro q6 q15 8 q12 73 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 11)) (Tropic.Pack.spot (Nat.pow 73 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 73 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 9)) (Tropic.Pack.spot (Nat.pow 73 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 8)) (Tropic.Pack.spot (Nat.pow 73 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 5))
     (Tropic.Pack.spot (Nat.pow 73 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 0))) (Tropic.Pack.spot (Nat.pow 73 11)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 73 9)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 4)) (Tropic.Pack.spot (Nat.pow 73 5))))) q91 0 (@Tropic.checked q6 q15 _ 73 rfl rfl) q60 :) :); have q94 := (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q93) :); have q95 := (@Iff.mpr (1 ≤ q2) (Tropic.Good q6 true true q13) (Tropic.Op.leSub q6 q7 q2) (Tropic.Step.sign_cover _ _ q94) :); have q97 := (fun (q81 : ¬Tropic.Cmp q6 (Scale.v Ceiling) q7 q4) =>
     have q96 := (@And.intro _ (Scale.Tiny Ceiling q4) q95 (@Iff.mpr _ _ (@Iff.refl _) q81) :); (q1 q96 :) :); have q99 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q7 73 rfl rfl) _ _
     (Tropic.spot_intro q6 q15 16 q4 73 rfl rfl) (Classical.byContradiction q97) q9 q98 :); have q104 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q66 _ q80) _ (Tropic.Mag.plus _ _ _ _ q99 _ q103) :);
     have q127 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q62) :); have q129 := (fun (q122 : ¬Tropic.Cmp q6 q21 q2 q10) => have q123 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q6 q15 1 q10 73 rfl rfl) q122 :); have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 1))) q123 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 9)))
     (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q47 q124) :); have q126 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q15 _ q2 _ (@Tropic.Lin.radd q6 q15 _ _ q47 q10 _ (Tropic.spot_intro q6 q15 1 q10 73 rfl rfl) q2 _
     (Tropic.spot_intro q6 q15 10 q2 73 rfl rfl) (@Tropic.Op.subRow q6 q2 q10))) _ q125 :); (Tropic.Lin.finish q6 q15 true q2 true (Tropic.Pack.spot (Nat.pow 73 10)) (Tropic.spot_intro q6 q15 10 q2 73 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 9)) (Tropic.Pack.spot (Nat.pow 73 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 9))))) q126 0 (@Tropic.checked q6 q15 _ 73 rfl rfl) q127 :) :); have q130 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 10 q2 73 rfl rfl) _ _
     (Tropic.spot_intro q6 q15 1 q10 73 rfl rfl) (Classical.byContradiction q129) (Tropic.Step.cmp_link _ q21 _ _ q63 q64) (Tropic.Mag.twoMark q6 q66) :); have q131 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q121 4) _
     (Tropic.Mag.times _ _ _ _ q130 6) :); have q132 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q113 3) _ q131 :); have q133 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q108 _ q110) _ q132 :);
     have q134 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q72 _ q104) _ q133 :); have q136 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q7 73 rfl rfl) _ _
     (Tropic.spot_intro q6 q15 12 q14 73 rfl rfl) q112 q9 _ q134 q135 :); have q137 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q15 q66 _ (@Tropic.Mag.times q6 q15 q66 _ (@Tropic.Mag.ofUnit q6 q15 q66 _ q16) 5) _
     (Tropic.Mag.ofUnit _ _ q66 _ q65)) _ (@Tropic.Mag.plus q6 q15 q66 _ q70 _ (@Tropic.Mag.plus q6 q15 q66 _ (Tropic.Mag.ofUnit _ _ q66 _ q80) _ q99)) :); have q138 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q15 q66 _
     (@Tropic.Mag.weak q6 q15 q66 q21 q10 _ (Tropic.spot_intro q6 q15 1 q10 73 rfl rfl) _ _ (@Tropic.spot_intro q6 q15 19 _ 73 rfl rfl) (@Tropic.Step.cost_lb q6 q10) (Tropic.Step.cmp_z _ _ _ _ q57) (Tropic.Mag.twoMark q6 q66)) 6) _
     (@Tropic.Mag.plus q6 q15 q66 _ (@Tropic.Mag.times q6 q15 q66 _ (@Tropic.Mag.strong q6 q15 q66 _ q7 _ (Tropic.spot_intro q6 q15 0 q7 73 rfl rfl) _ _ q100 q101 q9) 4) _ (Tropic.Mag.times _ _ _ _ q130 6)) :);
     have q139 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q15 q66 _ q103 _ (Tropic.Mag.times _ _ _ _ q109 6)) _ q138 :); have q140 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q15 18 _ 73 rfl rfl) _ _ q67 q68 q107 _
     (Tropic.Mag.plus _ _ _ _ q137 _ q139) (@Tropic.checked q6 q15 _ 73 rfl rfl) :); have q150 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q136 q140) q149 :); (Tropic.Mag.finish _ _ q150 :) :);
     have q152 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q15 8 q12 73 rfl rfl) q151 :); have q153 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q39) (Tropic.Pack.spot (Nat.pow 73 8)) q152 :);
     have q168 := (fun (q38 : ¬Tropic.Cmp q6 q21 q10 q11) => have q154 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q15 4 q11 73 rfl rfl) q38 :); have q157 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 73 4))) q154 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 5))) q156 :); (Tropic.Lin.finish q6 q15 true q10 true (Tropic.Pack.spot (Nat.pow 73 1)) (Tropic.spot_intro q6 q15 1 q10 73 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 8)) (Tropic.Pack.spot (Nat.pow 73 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 6))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 5)) (Tropic.Pack.spot (Nat.pow 73 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 6))))) (Tropic.Pack.spot (Nat.pow 73 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 73 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 5))))) (Tropic.Lin.plus _ _ _ _ _ q153 _ q157) 0 (@Tropic.checked q6 q15 _ 73 rfl rfl) q166 :) :); have q169 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q15 1 q10 73 rfl rfl) _ _ (Tropic.spot_intro q6 q15 4 q11 73 rfl rfl) (Classical.byContradiction q168) (Tropic.Step.cmp_z _ _ _ _ q57) (Tropic.Mag.twoMark q6 (Ej 50)) :);
     have q170 := (Tropic.Mag.plus _ _ _ _ q22 _ (Tropic.Mag.plus _ _ _ _ q37 _ q169) :); have q171 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q18 _ q17) _ q170 :); have q173 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q15 0 q7 73 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q10 73 rfl rfl) q57 q9 _ q171 q172 :); (Tropic.Mag.finish _ _ q173 :)
   exact Classical.byContradiction q174)

lemma glitter_decay : Ceiling.Tiny (z.k.dg * hexp (-z.fader)) := by
  have dg := z.k.dg_ge
  have ld : hlog z.k.dg ≤ z.fader / 2 := by (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1
                                             let q2 := hlog (NF.dg (k z))
                                             have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             let q4 := fader z / 2
                                             have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                             let q8 := Q 200000000
                                             let q9 := Tropic.Step.zero q7
                                             have q11 := fun (q5 : Tropic.Good q7 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q7 true true q8) (Tropic.Op.ltNot q7 q9 q8) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q8 true q5)
                                             let q12 := Tropic.Step.one q7
                                             have q13 := Tropic.Step.cmp_link q7 (Scale.v StageSize.U) q8 q12 (@And.right _ _ (@QS_cmp _)) q11
                                             let q15 := Q 510000000
                                             let q16 := Tropic.Op.inv q7 2
                                             have q17 := Tropic.Op.flipMul q7 (fader z) q16 q4 (Tropic.Op.divRow q7 (fader z) 2)
                                             have q18 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                                             let q19 := Tropic.Step.cost q7 (Scale.v StageSize.U)
                                             let q20 := Ej 0
                                             let q21 := Ej 75
                                             let q22 := Tropic.Op.sub q7 q20 q21
                                             let q23 : (Tropic.Basis q7) := { base := 27, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q19) fun h => q12) (Tropic.fork q7 2 (fun h =>
                                                                                Scale.v StageSize.U) fun h => q15)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q2) fun h => q20) (Tropic.fork q7 6 (fun h => q21) fun h => q22)))
                                                                                (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => q4) fun h => fader z) (Tropic.fork q7 10 (fun h => Tropic.Op.sub q7 q2 q4) fun h =>
                                               Tropic.Op.sub q7 (fader z) q21)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Op.sub q7 q20 q15) fun h => Tropic.Step.cost q7 q20) (Tropic.fork q7 14 (fun h => 2) (Tropic.fork q7 15
                                               (fun h => q16) fun h => Tropic.Op.sub q7 2 (Scale.v StageSize.U))))) }
                                             have q24 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q23 8 q4 27 rfl rfl) _ _ (Tropic.spot_intro q7 q23 9 (fader z) 27 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q17 q18)
                                             have q25 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 10 _ 27 rfl rfl) q4 _ (Tropic.spot_intro q7 q23 8 q4 27 rfl rfl) q2 _
                                               (@Tropic.spot_intro q7 q23 4 q2 27 rfl rfl) (@Tropic.Op.subRow q7 q2 q4))) 2
                                             have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q23 7 q22 27 rfl rfl) _ _ (Tropic.spot_intro q7 q23 6 q21 27 rfl rfl) _ _ (Tropic.spot_intro q7 q23 5 q20 27 rfl rfl)
                                               (Tropic.Op.subRow q7 q20 q21)
                                             have q27 := Tropic.Lin.rzPlus _ _ _ q26 _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 12 _ 27 rfl rfl) q15 _
                                               (@Tropic.spot_intro q7 q23 3 q15 27 rfl rfl) q20 _ (Tropic.spot_intro q7 q23 5 q20 27 rfl rfl) (@Tropic.Op.subRow q7 q20 q15)))
                                             have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 11 _ 27 rfl rfl) q21 _ (@Tropic.spot_intro q7 q23 6 q21 27 rfl rfl) _ _
                                               (Tropic.spot_intro q7 q23 9 (fader z) 27 rfl rfl) (@Tropic.Op.subRow q7 _ q21))) _ q27
                                             have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q24 _ q25) _ q28
                                             have q38 := Tropic.spot_intro q7 q23 11 (Tropic.Op.sub q7 (fader z) q21) 27 rfl rfl
                                             have q39 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q21) (@fader_eq z qi1))
                                             have q40 := @Iff.mp _ (Tropic.Good q7 true true q22) (Tropic.Op.leSub q7 q20 q21) (@And.left _ _ (@Ej_trigger _))
                                             have q41 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q7 q23 7 q22 27 rfl rfl) q40
                                             have q42 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q20 q15)) (Tropic.Op.eqSub q7 q20 q15) (And.left (And.right (Ej_trigger 0)))
                                             have q43 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q7 q23 12 _ 27 rfl rfl) (Tropic.Step.of_zero _ _ false q42)
                                             have q44 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q41 (Tropic.Pack.spot (Nat.pow 27 12)) q43
                                             have q45 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q38 q39) _ q44
                                             have q49 := @Nat.le_of_ble_eq_true (Nat.succ 200000000) 510000000 rfl
                                             have q50 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q15 q12) (@Iff.refl _) (Q_gap q49)
                                             let q51 := Tropic.Step.two q7
                                             have q53 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q23 1 q12 27 rfl rfl)
                                             have q54 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q53)
                                             have q55 := Tropic.spot_intro q7 q23 2 (Scale.v StageSize.U) 27 rfl rfl
                                             have q57 := Tropic.Mag.ofUnit _ _ q51 _ (Tropic.Mag.negUnit _ _ _ q53)
                                             have q60 := fun (q58 : Tropic.Good q7 false false q19) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q58)
                                             have q63 := Tropic.spot_intro q7 q23 4 q2 27 rfl rfl
                                             have q64 := Tropic.spot_intro q7 q23 1 q12 27 rfl rfl
                                             have q65 := StageLimits.log_dg (size z)
                                             have q68 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q23 13 _ 27 rfl rfl) (Tropic.Mag.rootMark q7 q20)
                                             have q69 := Tropic.Mag.ofUnit _ _ q20 _ q53
                                             have q70 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 75 rfl)
                                             have q71 := @Iff.mp _ (¬Tropic.Cmp q7 q20 q21 q12) (@Iff.refl _) q70
                                             have q76 := Tropic.checked q7 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))))) 27 rfl rfl
                                             have q78 := fun (q67 : Tropic.Cmp q7 q51 q21 q20) => have q72 := (Tropic.Step.cmp_link _ _ _ _ q67 (Tropic.Step.cmp_z _ _ _ _ q71) :); have q73 := (Tropic.Mag.weak _ _ _ q51 _ _
                                               (Tropic.spot_intro q7 q23 5 q20 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q23 13 _ 27 rfl rfl) (Tropic.Step.cost_lb q7 q20) q72 (Tropic.Mag.twoMark q7 q20) :);
                                               have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 6 q21 27 rfl rfl) _ _ (Tropic.spot_intro q7 q23 5 q20 27 rfl rfl) q67 (Tropic.Step.cmp_z _ _ _ _ q71)
                                               (Tropic.Mag.twoMark q7 q20) :); have q75 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q69 _ q68) _ (Tropic.Mag.plus _ _ _ _ q73 _ q74) :);
                                               have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ q64 _ _ (Tropic.spot_intro q7 q23 6 q21 27 rfl rfl) q71 q13 _ q75 q76 :); (Tropic.Mag.finish _ _ q77 :)
                                             have q80 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 12 _ 27 rfl rfl) q15 _
                                               (Tropic.spot_intro q7 q23 3 q15 27 rfl rfl) q20 _ (Tropic.spot_intro q7 q23 5 q20 27 rfl rfl) (@Tropic.Op.subRow q7 q20 q15)))
                                             have q84 := fun (q79 : ¬Tropic.Promo q7 true q15 q20) => have q81 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q23 5 q20 27 rfl rfl) q79 :); have q82 := (Tropic.Lin.plus _ _ _ _
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q81 (Tropic.Pack.spot (Nat.pow 27 12)) q43 :);
                                               (Tropic.Lin.finish q7 q23 true q15 true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q7 q23 3 q15 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 27 5))) (Tropic.Pack.spot (Nat.pow 27 12)))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q82) 0 (@Tropic.checked q7 q23 _ 27 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 q9 q15) (@And.left _ _
                                               (@Q_large _))) :)
                                             have q85 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q84)
                                             have q86 := Tropic.Step.cmp_link _ q51 _ _ q85 (Tropic.Step.cmp_z _ _ _ _ q50)
                                             have q87 := Tropic.Mag.strong _ _ q51 _ _ _ (Tropic.spot_intro q7 q23 5 q20 27 rfl rfl) _ _ (Tropic.spot_intro q7 q23 6 q21 27 rfl rfl) q78 q86
                                             have q94 := fun (q89 : Tropic.Promo q7 true q21 q20) => have q90 := (Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q7 q23 6 q21 27 rfl rfl) _ _ (Tropic.spot_intro q7 q23 5 q20 27 rfl rfl)
                                               (Tropic.Step.promo_cmp _ _ _ _ q89) (Tropic.Step.cmp_z _ _ _ _ q71) (Tropic.Mag.twoMark q7 q20) :); have q91 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q23 q20 q51 q20 _
                                               (Tropic.spot_intro q7 q23 5 q20 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q23 13 _ 27 rfl rfl) (Tropic.Step.cost_lb q7 q20) (@Tropic.Step.cmp_link q7 q51 q21 q20
                                               (@Tropic.Step.promo_cmp q7 q21 q20 _ q89) (Tropic.Step.cmp_z _ _ _ _ q71)) (Tropic.Mag.twoMark q7 q20)) _ q90 :); have q92 := (Tropic.Mag.plus _ _ _ _
                                               (Tropic.Mag.plus _ _ _ _ q69 _ q68) _ q91 :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ q64 _ _ (Tropic.spot_intro q7 q23 6 q21 27 rfl rfl) q71 q13 _ q92 q76 :);
                                               (Tropic.Mag.finish _ _ q93 :)
                                             have q95 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q23 5 q20 27 rfl rfl) q94
                                             have q101 := fun (q99 : ¬Tropic.Promo q7 true q15 q21) => Tropic.Lin.finish q7 q23 true q15 true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q7 q23 3 q15 27 rfl rfl) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 27 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 27 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.spot (Nat.pow 27 12))))
                                               (@Tropic.Lin.plus q7 q23 _ q15 _ (@Tropic.Lin.plus q7 q23 _ q15 _ (@Tropic.Lin.ofZero q7 q23 _ q15 _ q27) _ (@Tropic.Lin.ofNotPromo q7 q23 q15 _ q21 _
                                               (Tropic.spot_intro q7 q23 6 q21 27 rfl rfl) q99)) _ q44) 0 (@Tropic.checked q7 q23 _ 27 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 q9 q15) (@And.left _ _ (@Q_large _)))
                                             have q102 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q101)
                                             have q104 := fun (q88 : ¬Tropic.Cmp q7 q51 q21 q22) => have q96 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q23 7 q22 27 rfl rfl) q88 :);
                                               have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q95 (Tropic.Pack.spot (Nat.pow 27 7)) q96 :); have q98 := (Tropic.Lin.plus _ _ _ _ _
                                               (@Tropic.Lin.ofZero q7 q23 _ q21 _ (@Tropic.Lin.rzNeg q7 q23 _ q26)) _ q97 :);
                                               (Tropic.Lin.finish q7 q23 true q21 true (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.spot_intro q7 q23 6 q21 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 27 5))) (Tropic.Pack.spot (Nat.pow 27 7)))) q98 0 (@Tropic.checked q7 q23 _ 27 rfl rfl) q102 :)
                                             have q105 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 6 q21 27 rfl rfl) _ _ (Tropic.spot_intro q7 q23 7 q22 27 rfl rfl) (Classical.byContradiction q104)
                                               (Tropic.Step.cmp_z _ _ _ _ q71) (Tropic.Mag.rootMark q7 q51)
                                             have q106 := Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q7 q23 3 q15 27 rfl rfl) _ _ (Tropic.spot_intro q7 q23 5 q20 27 rfl rfl) q85 (Tropic.Step.cmp_z _ _ _ _ q50)
                                               (Tropic.Mag.rootMark q7 q51)
                                             have q113 := fun (q111 : ¬Tropic.Good q7 true false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q7 true true q15) (Tropic.Op.ltNot q7 q9 q15) (@And.left _ _ (@Q_large _))
                                               (Tropic.Step.sign_cover _ _ q111)
                                             have q114 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q7 q23 3 q15 27 rfl rfl) (Classical.byContradiction q113)
                                             have q115 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 3)) q114 (Tropic.Pack.spot (Nat.pow 27 12)) (@Tropic.Lin.ofGood q7 q23 _ q22 _ _ _ (@Tropic.spot_intro q7 q23 12 _ 27 rfl rfl)
                                               (Tropic.Step.of_zero _ _ false q42))
                                             have q116 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 11)) (@Tropic.Lin.ofGood q7 q23 _ q22 _ _ _ q38 q39) _ q115
                                             have q119 := fun (q117 : Tropic.Good q7 true false q22) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q104) (Tropic.Step.cmp_z _ _ _ _ q71) (Tropic.Step.sign_zero _ _ q117 q40)
                                             have q122 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q104) (Tropic.Step.cmp_z _ _ _ _ q71)
                                             have q126 := @Iff.mp _ (¬Tropic.Cmp q7 q51 q15 q12) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                             have q127 := Tropic.checked q7 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 27 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 27 7)))))))) 27 rfl rfl
                                             have q132 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q23 14 2 27 rfl rfl) _ _ q64 _ _ (Tropic.Op.castRow q7 2)
                                             have q133 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q7 q23 _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.rscale q7 q23 q16 _
                                               (Tropic.spot_intro q7 q23 15 q16 27 rfl rfl) q12 _ q64 2 1 q18)) 2) _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 16 _ 27 rfl rfl) _ _ q55 _ _
                                               (Tropic.spot_intro q7 q23 14 2 27 rfl rfl) (@Tropic.Op.subRow q7 _ _))
                                             have q134 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q132 _ q133)
                                             have q135 := Tropic.spot_intro q7 q23 16 (Tropic.Op.sub q7 2 (Scale.v StageSize.U)) 27 rfl rfl
                                             have q136 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 2 (Scale.v StageSize.U))) (Tropic.Op.leSub q7 2 (Scale.v StageSize.U)) (Scale.two_le (QS 200000000))
                                             have q139 := fun (q131 : ¬Tropic.Promo q7 true q16 (Scale.v StageSize.U)) => have q137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))
                                               (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q55 q131) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q135 q136) :);
                                               (Tropic.Lin.finish q7 q23 true q16 true (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.spot_intro q7 q23 15 q16 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                  (Tropic.Pack.spot (Nat.pow 27 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 15)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 1)) 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 27 16)) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))))) (Tropic.Lin.plus _ _ _ _ _ q134 _ q137) 3 (@Tropic.checked q7 q23 _ 27 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q18) :)
                                             have q140 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q139)
                                             have q143 := fun (q141 : Tropic.Good q7 false false q16) => Tropic.Op.scalePos _ _ _ _ q18 (Tropic.Step.of_zero _ _ true q141)
                                             have q144 := Tropic.Mag.weak _ _ _ _ _ _ q55 _ _ q64 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q51 _ _ q140 q143) (Tropic.Mag.rootMark q7 q8)
                                             have q148 := Tropic.Mag.strong _ _ q8 _ _ _ (Tropic.spot_intro q7 q23 5 q20 27 rfl rfl) _ _ (Tropic.spot_intro q7 q23 6 q21 27 rfl rfl) q78 q86
                                             have q151 := fun (q1 : ¬q2 ≤ q4) => have q34 := (fun (q32 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q2 q4)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q2 q4)
                                               (@Tropic.Step.sign_cover q7 _ q32)) :); have q35 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q7 q23 10 _ 27 rfl rfl) (Classical.byContradiction q34) :);
                                               have q36 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 10)) q35 2 :); have q47 := (fun (q14 : ¬Tropic.Promo q7 true q15 q2) => have q30 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                               (Tropic.spot_intro q7 q23 4 q2 27 rfl rfl) q14 :); have q31 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) q30 2 :); have q37 := (Tropic.Lin.plus _ _ _ _ _
                                               (Tropic.Lin.ofZero _ _ true q15 _ q29) _ (Tropic.Lin.plus _ _ _ _ _ q31 _ q36) :); (Tropic.Lin.finish q7 q23 true q15 true (Tropic.Pack.spot (Nat.pow 27 3))
                                               (@Tropic.spot_intro q7 _ 3 q15 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 8)) 2)
                                               (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 9)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10))
                                               (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12))
                                               (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) 2)
                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 10)) 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))
                                               (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q45) 0 (@Tropic.checked q7 q23 _ 27 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 q9 q15) (@And.left _ _
                                               (@Q_large _))) :) :); have q48 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q47) :); have q52 := (Tropic.Step.cmp_link _ q51 _ _ q48 (Tropic.Step.cmp_z _ _ _ _ q50) :);
                                               have q109 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 10)) (@Tropic.Lin.ofGood q7 q23 _ q22 _ _ _ (@Tropic.spot_intro q7 q23 10 _ 27 rfl rfl)
                                               (Classical.byContradiction q34)) 2 :); have q121 := (fun (q107 : ¬Tropic.Cmp q7 q51 q22 q2) => have q108 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))
                                               (Tropic.Lin.ofSmall _ _ true _ true _ _ q63 q107) 2 :); have q110 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q23 _ q22 _ q29) _ (Tropic.Lin.plus _ _ _ _ _ q108 _ q109) :);
                                               (Tropic.Lin.finish q7 q23 true q22 false (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.spot_intro q7 q23 7 q22 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 8)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 9)) 1))) (Tropic.Pack.times (Tropic.Pack.swap
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) 2)) (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))))
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))))))
                                               (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 10)) 2))) (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 27 11)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Lin.plus _ _ _ _ _ q110 _ q116) 0
                                               (@Tropic.checked q7 q23 _ 27 rfl rfl) q119 :) :); have q123 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 7 q22 27 rfl rfl) _ _ q63 (Classical.byContradiction q121) q122
                                               (Tropic.Mag.rootMark q7 q51) :); have q124 := (Tropic.Mag.plus _ _ _ _ q105 _ (Tropic.Mag.plus _ _ _ _ q106 _ q123) :); have q129 := (fun (q56 : Tropic.Cmp q7 q51 q19 q12) =>
                                               have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q19 27 rfl rfl) _ _ (Tropic.spot_intro q7 q23 1 q12 27 rfl rfl) q56 q60 (Tropic.Mag.rootMark q7 q51) :);
                                               have q62 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q19 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q57 _ q61) (@Tropic.checked q7 q23 _ 27 rfl rfl) :);
                                               have q66 := (Tropic.Mag.weak _ _ _ _ _ _ q63 _ _ q64 q65 q52 q62 :); have q125 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q66 _ q87) _ q124 :);
                                               have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 1 q12 27 rfl rfl) _ _ (Tropic.spot_intro q7 q23 3 q15 27 rfl rfl) q126 q13 _ q125 q127 :);
                                               (Tropic.Mag.finish _ _ q128 :) :); have q130 := (Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q7 q23 0 q19 27 rfl rfl) _ _ q55 (Tropic.Step.cost_ub _ _ q129) q60
                                               (Tropic.Mag.twoMark q7 q8) :); have q145 := (Tropic.Mag.plus _ _ _ _ q54 _ (Tropic.Mag.plus _ _ _ _ q130 _ q144) :); have q146 := (Tropic.Mag.forceMark _ _ _ _ _
                                               (Tropic.spot_intro q7 q23 0 q19 27 rfl rfl) _ q145 (@Tropic.checked q7 q23 _ 27 rfl rfl) :); have q147 := (Tropic.Mag.weak _ _ _ _ _ _ q63 _ _ q64 q65 q52 q146 :);
                                               have q149 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q147 _ q148) _ (@Tropic.Mag.plus q7 q23 q8 _ (@Tropic.Mag.weak q7 q23 q8 q51 q21 _
                                               (Tropic.spot_intro q7 q23 6 q21 27 rfl rfl) q22 _ (Tropic.spot_intro q7 q23 7 q22 27 rfl rfl) (Classical.byContradiction q104) (Tropic.Step.cmp_z _ _ _ _ q71) (Tropic.Mag.twoMark q7 q8)) _
                                               (@Tropic.Mag.plus q7 q23 q8 _ (@Tropic.Mag.weak q7 q23 q8 q51 q15 _ (Tropic.spot_intro q7 q23 3 q15 27 rfl rfl) q20 _ (Tropic.spot_intro q7 q23 5 q20 27 rfl rfl) q85
                                               (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.twoMark q7 q8)) _ (@Tropic.Mag.weak q7 q23 q8 q51 q22 _ (Tropic.spot_intro q7 q23 7 q22 27 rfl rfl) q2 _ q63 (Classical.byContradiction q121) q122
                                               (Tropic.Mag.twoMark q7 q8)))) :); have q150 := (Tropic.Mag.forceOut _ _ _ _ _ _ q64 _ _ (Tropic.spot_intro q7 q23 3 q15 27 rfl rfl) q50 q13 _ q149 q127 :); (Tropic.Mag.finish _ _ q150 :)
                                             exact Classical.byContradiction q151)
  have hp : 1 ≤ z.fader := z.wax.1
  have : 0 ≤ z.k.dg * hexp (-z.fader) ∧ z.k.dg * hexp (-z.fader) ≤ (z.fader/2)⁻¹ := by
    constructor <;> (first
                     | (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q3 : (Cash.Proof.Setup (Obj.El (fixed ℝ))) := { f := instFieldHy, o := instLinearOrderHy, h := q2 }
                        have q4 := @Cash.L.linkOne (Obj.El (fixed ℝ)) q3 Cash.L.HRules.hyperLaw
                        have q6 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _))
                          (@Cash.Proof.azr _ _ _)) (And.left (Cash.L.HRules.exp (-fader z)))
                        have q7 := @Cash.Proof.normAtom (Obj.El (fixed ℝ)) q3 (NF.dg (k z))
                        have q8 := @Cash.Proof.normAtom (Obj.El (fixed ℝ)) q3 (hexp (-fader z))
                        have q9 := @Cash.Proof.epsL (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre (hexp (-fader z)) 1 Cash.Proof.eps)
                        have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (NF.dg (k z)) _ _ _ 1 q9) rfl
                        have q11 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre (NF.dg (k z)) 1 (Cash.Proof.pre (hexp (-fader z)) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q12 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q7 q8 q10) q11
                        have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El (fixed ℝ)) q3) q12 (@Cash.Proof.azl _ _ _)
                        have q15 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre (NF.dg (k z)) 1 (Cash.Proof.pre (hexp (-fader z)) 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q18 := @Cash.Proof.hpos (Obj.El (fixed ℝ)) q3 (⟨1, 0, 0⟩) rfl
                        have q19 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne (Obj.El (fixed ℝ)) q3) q19
                        have q21 := Cash.Proof.normSub _ _ _ _ _ q7 q20 (@Cash.Proof.ajs _ _ _ _)
                        have q22 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 dg
                        have q23 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q24 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre (NF.dg (k z)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q25 := @Cash.Proof.azl (Obj.El (fixed ℝ)) q3 Cash.Proof.z
                        have q26 := Cash.L.negD _ _ 5 (Cash.Proof.both _ _ _ _ _ _ _ q23 q24 q25) (Cash.L.packD _ _ q22)
                        have q27 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre (NF.dg (k z)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q28 := Cash.L.negD _ _ 6 (Cash.Proof.both _ _ _ _ _ _ _ q19 q27 q25) q26
                        have q30 := fun (q1 : ¬0 ≤ NF.dg (k z) * hexp (-fader z)) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (@Cash.Proof.negLE _ _ _ _ q1) :); have q17 := (fun (q5 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩
                          (Cash.Proof.pre (NF.dg (k z)) 1 Cash.Proof.eps)) 5) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf _ _ _ _ _ _ _ _ (@Cash.Proof.preL _ _ _ _ _ _ 1 (@Cash.Proof.epsL _ _ _)) rfl) _ 1 2 q5 (Cash.L.packD _ _ q6)
                          (Cash.L.negD _ _ 1 q15 (Cash.L.packD _ _ q14)) rfl :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normAtom _ _ _)) q4
                                                                                    (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _) _ 1 5 _ (Cash.L.refute _ _ q17)
                                                                                    (Cash.L.packD _ _ q18) q28 (@Cash.L.topD _ _ _) rfl :)
                        exact Classical.byContradiction q30)
                     | (set_option backward.isDefEq.respectTransparency false in
                        let q2 := fixed ℝ
                        let q3 := NF.dg (k z)
                        let q4 := fader z
                        let q5 := hexp (-q4)
                        have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q7 := q4 / 2
                        let q8 := q7⁻¹
                        have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q11 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q10 }
                        let q12 := Cash.Proof.pre (hlog q7) 1 Cash.Proof.eps
                        let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                        let q14 := Cash.Proof.pre q4 1 Cash.Proof.eps
                        have q15 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q11 Cash.Proof.eps) rfl
                        have q16 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (Obj.El q2) q11 2) q15
                        have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q14) rfl
                        have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q11 q4) q16 q17
                        have q19 := Eq.trans (@Cash.Rules.div_rule (Obj.El q2) q11 q4 2) q18
                        have q20 := Cash.L.linkGiven _ _ _ q19 (@Cash.Proof.normAtom (Obj.El q2) q11 (hlog q7))
                        let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                        have q23 := @Cash.L.linkAtom (Obj.El q2) q11 Cash.L.HRules.hyperLaw q22
                        have q24 := @Cash.L.linkOne (Obj.El q2) q11 Cash.L.HRules.hyperLaw
                        have q25 := @Cash.Proof.cLeaf (Obj.El q2) q11 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q26 := Cash.Proof.left0 _ _ _ _ _ q25 (@Cash.Proof.azl (Obj.El q2) q11 q22)
                        have q27 := Cash.L.packD _ _ (@Cash.Proof.hpos (Obj.El q2) q11 (⟨1, 0, 0⟩) rfl)
                        have q28 := @Cash.Proof.cLeaf (Obj.El q2) q11 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne (Obj.El q2) q11) q28
                        have q30 := @Cash.Proof.ajs (Obj.El q2) q11 q22 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                        have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q11 q4) q29 q30
                        have q32 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q31 hp
                        have q33 := @Cash.Proof.cLeaf (Obj.El q2) q11 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q34 := Cash.Proof.both _ _ _ _ _ _ _ q25 q33 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                        have q35 := @Cash.Proof.cLeaf (Obj.El q2) q11 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q36 := Cash.Proof.both _ _ _ _ _ _ _ q28 q35 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                        have q37 := Cash.L.negD _ _ 6 q36 (Cash.L.negD _ _ 5 q34 (Cash.L.packD _ _ q32))
                        have q39 := fun (q21 : Cash.L.D q22 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q23 q24 q26 (@Cash.Proof.azr _ _ _) _ 1 5 _ q21 q27 q37 (@Cash.L.topD _ _ _) rfl
                        have q40 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos (Obj.El q2) q11 (⟨1, 0, 1⟩) rfl) q17 (Cash.L.refute _ _ q39)
                        have q41 := @Cash.Proof.cLeaf (Obj.El q2) q11 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q42 := @Cash.Proof.cLeaf (Obj.El q2) q11 q14 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                        have q43 := Cash.Proof.both _ _ _ _ _ _ _ q41 q42 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                        have q44 := Cash.Proof.both _ _ _ _ _ _ _ q28 q43 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                        have q46 := fun (q9 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q13 (Cash.Proof.leaf ⟨0, 1, 1⟩ q14))) 1) => Cash.L.tangentWeak _ _ _ _ q20 (@Cash.Proof.left0 _ _ _ _ _ _ _
                          (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.left1 _ _ _ _ q13 _ _ (@Cash.Proof.left0 _ _ _ _ q13 _ _ (@Cash.Proof.cLeaf _ _ q12 _ _ rfl) (@Cash.Proof.azl _ _ _))
                          (@Cash.Proof.aj _ _ _ _)) q40 (Cash.L.negD _ _ _ q44 q9)
                        have q47 := @Cash.L.unpackD (Obj.El q2) q11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) (Cash.Proof.leaf ⟨1, 0, 1⟩ q14))) Cash.Proof.Kind.ge
                          (Cash.L.negD _ _ _ q44 (Cash.L.refute _ _ q46))
                        have q48 := @Cash.Proof.hpos (Obj.El q2) q11 (⟨100000000, 0, 69314718⟩) rfl
                        have q49 := @Cash.L.linkAtom (Obj.El q2) q11 Cash.L.HRules.hyperLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                        let q50 : (Obj.El q2) := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps
                        have q51 := @Cash.Proof.cLeaf (Obj.El q2) q11 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q52 := @Cash.Proof.azr (Obj.El q2) q11 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                        have q53 := Cash.L.log2Upper _ _ q49 (Cash.Proof.left1 _ _ _ _ _ q51 q52)
                        have q54 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q11 Cash.Proof.eps) rfl
                        have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q50) rfl
                        have q56 := Cash.Proof.mulL _ _ _ _ _ _ q54 q55 (@Cash.Proof.aj _ _ _ _)
                        have q57 := Cash.L.posScaleD _ _ _ 1 q48 q56 (Cash.L.packD _ _ q53)
                        have q58 := @Cash.L.unpackD (Obj.El q2) q11 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ q50)) Cash.Proof.Kind.gt q57
                        have q59 := @Cash.Proof.hpos (Obj.El q2) q11 (⟨69314719, 0, 0⟩) rfl
                        have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨69314719, 0, 0⟩) (⟨69314719, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q11 Cash.Proof.eps) rfl
                        have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨69314719, 0, 0⟩) (⟨0, 100000000, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q50) rfl
                        have q62 := Cash.Proof.mulL _ _ _ _ _ _ q60 q61 (@Cash.Proof.aj _ _ _ _)
                        let q63 := Cash.Proof.pre (hlog q3) 1 Cash.Proof.eps
                        have q64 := @Cash.Proof.cLeaf (Obj.El q2) q11 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q11 (hlog q3)) q64
                        have q66 := @Cash.Proof.aj (Obj.El q2) q11 (Cash.Proof.leaf ⟨1, 0, 1⟩ q14) (Cash.Proof.leaf ⟨0, 1, 0⟩ q63)
                        have q67 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q19 q65 q66) ld
                        have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q14) rfl
                        have q69 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q63) rfl
                        have q70 := Cash.Proof.mulL _ _ _ _ _ _ q68 q69 (@Cash.Proof.aj _ _ q22 _)
                        have q71 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos (Obj.El q2) q11 (⟨2, 0, 0⟩) rfl) q70 (Cash.L.packD _ _ q67)
                        have q72 := @Cash.L.unpackD (Obj.El q2) q11 (Cash.Proof.node q22 (Cash.Proof.leaf ⟨0, 2, 0⟩ q63)) Cash.Proof.Kind.ge q71
                        have q73 := Cash.Proof.hmul _ _ _ _ _ q72 (@Cash.Proof.hpos (Obj.El q2) q11 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.mulL _ _ q22 _ _ _ _ _ q17 (@Cash.Proof.mLeaf _ _ q63 _ q63 _ _ _ (@Cash.Proof.epsR
                          (Obj.El q2) q11 q63) rfl) q66)
                        have q74 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q11 (hlog q7)) q41
                        let q75 := Cash.Proof.pre (hlog q8) 1 Cash.Proof.eps
                        have q76 := @Cash.Proof.cLeaf (Obj.El q2) q11 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q77 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q11 (hlog q8)) q76
                        have q78 := @Cash.Proof.ajs (Obj.El q2) q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) (Cash.Proof.leaf ⟨0, 1, 0⟩ q75)
                        have q79 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q74 q77 q78) (And.right (And.right (Cash.L.HRules.inv q7)))
                        have q80 := @Cash.Proof.cLeaf (Obj.El q2) q11 q75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q81 := @Cash.Proof.cLeaf (Obj.El q2) q11 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q82 := Cash.Proof.both _ _ _ _ _ _ _ q80 q81 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                        let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q75
                        have q84 := @Cash.L.unpackD (Obj.El q2) q11 (Cash.Proof.node q83 q13) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q82 (Cash.L.packD _ _ q79))
                        have q85 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q73 q84 (@Cash.Proof.right1 _ _ q83 q13 _ _ _ (@Cash.Proof.ajs _ _ _ q13) (@Cash.Proof.aj _ _ q83 _))
                        have q86 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q58 q59 q62) q85 (@Cash.Proof.both _ _ _ _ q83 _ _ _ _ (@Cash.Proof.aj _ _ _ q83) (@Cash.Proof.aj _ _ _ _)
                          (@Cash.Proof.aj _ _ _ _))
                        let q88 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 (Cash.Proof.pre q5 1 Cash.Proof.eps))
                        let q89 := Cash.Proof.pre (Cash.L.Lg q88) 1 Cash.Proof.eps
                        let q90 := Cash.Proof.leaf ⟨1, 0, 0⟩ q89
                        let q91 := Cash.Proof.node (Cash.Proof.node q90 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog q5) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ q63)
                        have q92 := @Cash.L.linkAtom (Obj.El q2) q11 Cash.L.HRules.hyperLaw q88
                        have q93 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q11 q3) (@Cash.Proof.normAtom (Obj.El q2) q11 (hlog q3))
                        have q94 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q11 q5) (@Cash.Proof.normAtom (Obj.El q2) q11 (hlog q5))
                        have q95 := @Cash.Proof.epsL (Obj.El q2) q11 (Cash.Proof.pre q5 1 Cash.Proof.eps)
                        have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q95) rfl
                        have q97 := @Cash.Proof.ajs (Obj.El q2) q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q63) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (hlog q5) 1 Cash.Proof.eps))
                        have q98 := @Cash.Proof.cLeaf (Obj.El q2) q11 q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q99 := @Cash.Proof.cLeaf (Obj.El q2) q11 (Cash.Proof.pre (hlog q5) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q100 := Cash.Proof.left1 _ _ _ _ _ q99 (@Cash.Proof.azr (Obj.El q2) q11 q90)
                        have q101 := Cash.Proof.both _ _ _ _ _ _ _ q100 q98 (@Cash.Proof.azr (Obj.El q2) q11 q90)
                        have q102 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q93 q94 q92 q96 q97 q101
                        have q105 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q3 _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q11 q3) q29 (@Cash.Proof.ajs _ _ _ _)) dg
                        have q106 := @Cash.Proof.cLeaf (Obj.El q2) q11 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q107 := Cash.Proof.both _ _ _ _ _ _ _ q25 q106 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                        have q108 := @Cash.Proof.cLeaf (Obj.El q2) q11 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q109 := Cash.Proof.both _ _ _ _ _ _ _ q28 q108 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                        have q110 := Cash.L.negD _ _ 6 q109 (Cash.L.negD _ _ 5 q107 (Cash.L.packD _ _ q105))
                        have q112 := fun (q104 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q93 q24 (@Cash.Proof.left0 _ _ _ _ _ _ _ q25 (@Cash.Proof.azl _ _ _))
                          (@Cash.Proof.azr _ _ _) _ 1 5 _ q104 q27 q110 (@Cash.L.topD _ _ _) rfl
                        have q113 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ q5 _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q11 q5) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl
                          (Obj.El q2) q11 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (And.left (Cash.L.HRules.exp (-q4)))
                        have q115 := fun (q103 : Cash.L.D q88 6) => Cash.L.Product.conflict _ _ _ q96 _ 1 _ (Cash.L.refute _ _ q112) (Cash.L.packD _ _ q113) q103 rfl
                        have q116 := @Cash.L.weaken (Obj.El q2) _ q88 1 3 rfl (Cash.L.refute _ _ q115)
                        have q117 := fun (q87 : Cash.L.D q91 3) => Cash.L.orClash _ _ _ _ q102 q116 q87
                        have q118 := @Cash.L.unpackD (Obj.El q2) q11 q91 Cash.Proof.Kind.eq (Cash.L.refute _ _ q117)
                        have q119 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q63) rfl
                        have q120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q89) rfl
                        have q121 := @Cash.Proof.epsR (Obj.El q2) q11 (Cash.Proof.pre (hlog q5) 1 Cash.Proof.eps)
                        have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q121 (@Eq.refl Bool true)
                        have q123 := @Cash.Proof.aj (Obj.El q2) q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q89) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (hlog q5) 1 Cash.Proof.eps))
                        have q124 := @Cash.Proof.aj (Obj.El q2) q11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q89) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (hlog q5) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ q63)
                        have q125 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q120 q122 q123) q119 q124
                        have q126 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q11 q4) q33
                        have q127 := @Cash.Proof.cLeaf (Obj.El q2) q11 (Cash.Proof.pre (hlog q5) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q128 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q11 (hlog q5)) q127
                        have q129 := @Cash.Proof.ajs (Obj.El q2) q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q14) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog q5) 1 Cash.Proof.eps))
                        have q130 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q126 q128 q129) (And.right (Cash.L.HRules.exp (-q4)))
                        have q131 := Cash.L.negD _ _ 4 (@Cash.Proof.both _ _ _ _ _ q22 _ _ _ q99 q35 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)) (Cash.L.packD _ _ q130)
                        have q132 := @Cash.L.unpackD (Obj.El q2) q11 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (hlog q5) 1 Cash.Proof.eps)) q22) Cash.Proof.Kind.eq q131
                        have q133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q14) rfl
                        have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q121 rfl
                        have q135 := @Cash.Proof.aj (Obj.El q2) q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog q5) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
                        have q136 := Cash.Proof.heqMul _ _ _ q132 (Cash.Proof.mulL _ _ _ _ _ _ q134 q133 q135)
                        have q137 := @Cash.Proof.hpos (Obj.El q2) q11 (⟨50000000, 0, 34657358⟩) rfl
                        have q138 := @Cash.Proof.cLeaf (Obj.El q2) q11 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                        have q139 := @Cash.Proof.azl (Obj.El q2) q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q50)
                        have q140 := Cash.L.log2Lower _ _ q49 (Cash.Proof.left0 _ _ _ _ _ q138 q139)
                        have q141 := @Cash.Proof.cLeaf (Obj.El q2) q11 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q142 := Cash.Proof.both _ _ _ _ _ _ _ q138 q141 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                        have q143 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q11 Cash.Proof.eps) rfl
                        have q144 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q50) rfl
                        have q145 := Cash.Proof.mulL _ _ _ _ _ _ q143 q144 (@Cash.Proof.aj _ _ _ _)
                        have q146 := Cash.L.posScaleD _ _ _ 2 q137 q145 (Cash.L.negD _ _ 1 q142 (Cash.L.packD _ _ q140))
                        have q147 := @Cash.Proof.cLeaf (Obj.El q2) q11 q50 (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                        have q148 := Cash.Proof.both _ _ _ _ _ _ _ q28 q147 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                        have q149 := @Cash.L.unpackD (Obj.El q2) q11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ q50)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q148 q146)
                        have q150 := @Cash.Proof.hpos (Obj.El q2) q11 (⟨69314718, 0, 0⟩) rfl
                        have q151 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨69314718, 0, 0⟩) (⟨0, 69314718, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q11 Cash.Proof.eps) rfl
                        have q152 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨69314718, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q50) rfl
                        have q153 := Cash.Proof.mulL _ _ _ _ _ _ q151 q152 (@Cash.Proof.aj _ _ _ _)
                        have q154 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q136 (Cash.Proof.hmul _ _ _ _ _ q149 q150 q153) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _)
                          (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
                        have q155 := @Cash.Proof.azl (Obj.El q2) q11 (Cash.Proof.leaf ⟨100000000, 0, 0⟩ q50)
                        have q156 := @Cash.Proof.aj (Obj.El q2) q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q89) (Cash.Proof.leaf ⟨100000000, 0, 0⟩ q50)
                        have q157 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q127 q155) q156
                        have q158 := @Cash.Proof.ajs (Obj.El q2) q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q63) (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
                        have q159 := @Cash.Proof.aj (Obj.El q2) q11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q89) (Cash.Proof.leaf ⟨100000000, 0, 0⟩ q50)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q14) (Cash.Proof.leaf ⟨1, 0, 0⟩ q63))
                        have q160 := @Cash.Proof.aj (Obj.El q2) q11 (Cash.Proof.leaf ⟨0, 69314718, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q89) (Cash.Proof.leaf ⟨100000000, 0, 0⟩ q50))
                          (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q14) (Cash.Proof.leaf ⟨1, 0, 0⟩ q63)))
                        have q161 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q157 q158 q159) q160
                        have q162 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q118 q125) q154 q161
                        have q165 := And.right (@Cash.Rules.inv_rule (Obj.El q2) q11 q7)
                        have q171 := @Cash.Proof.cLeaf (Obj.El q2) q11 q14 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                        have q172 := @Cash.Proof.azl (Obj.El q2) q11 (Cash.Proof.leaf ⟨0, 1, 1⟩ q14)
                        have q173 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q11) (Cash.Proof.normNeg _ _ _ q19 q171) q172
                        have q175 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q14) rfl
                        have q176 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos (Obj.El q2) q11 (⟨1, 0, 1⟩) rfl) q175 (@Cash.L.negD _ _ q22 _ 1 q33 (Cash.L.refute _ _ q39))
                        have q178 := fun (q170 : q7 ≤ 0) => have q174 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q173 q170 :); have q177 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ q174) q176 :); (Cash.L.botD _ q177 :)
                        have q179 := fun (q164 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 1 Cash.Proof.eps)) 6) => have q169 := (fun (q166 : 0 < q7⁻¹) => have q167 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                          (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.invOther _ _ q7 q7 _ _ q19 q19 (@Cash.Proof.normAtom _ _ q8)) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl
                          (Obj.El q2) q11 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) q166 :); have q168 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q167) q164 :); (Cash.L.botD _ q168 :) :); (Or.elim (And.left (And.right q165)) q169 q178 :)
                        have q180 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q11 q3) (@Cash.Proof.normAtom (Obj.El q2) q11 q5) q96
                        have q181 := @Cash.Proof.cLeaf (Obj.El q2) q11 (Cash.Proof.pre q8 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q182 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q11 q8) q181
                        have q183 := @Cash.Proof.ajs (Obj.El q2) q11 q88 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q8 1 Cash.Proof.eps))
                        have q185 := @Cash.Proof.cLeaf (Obj.El q2) q11 (Cash.Proof.pre q8 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q186 := @Cash.Proof.cLeaf (Obj.El q2) q11 (Cash.Proof.pre q3 1 (Cash.Proof.pre q5 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q187 := Cash.Proof.both _ _ _ _ _ _ _ q185 q186 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                        have q188 := @Cash.Proof.cLeaf (Obj.El q2) q11 (Cash.Proof.pre q3 1 (Cash.Proof.pre q5 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q189 := Cash.Proof.both _ _ _ _ _ _ _ q181 q188 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                        have q191 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q11 q8) (@Cash.Proof.normAtom (Obj.El q2) q11 (hlog q8))
                        have q192 := Cash.Proof.left0 _ _ _ _ _ q185 (@Cash.Proof.azl (Obj.El q2) q11 q88)
                        have q193 := Cash.Proof.left0 _ _ _ _ _ q80 (@Cash.Proof.azl (Obj.El q2) q11 q90)
                        have q194 := @Cash.Proof.cLeaf (Obj.El q2) q11 q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q195 := Cash.Proof.both _ _ _ _ _ _ _ q76 q194 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                        have q200 := @Cash.Proof.cLeaf (Obj.El q2) q11 q50 (⟨0, 100000000, 0⟩) (⟨100000000, 0, 0⟩) rfl
                        have q201 := @Cash.Proof.aLeaf (Obj.El q2) q11 q14 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                        have q202 := Cash.Proof.both _ _ _ _ _ _ _ q201 q98 (@Cash.Proof.azr _ _ _)
                        have q203 := @Cash.Proof.aj (Obj.El q2) q11 q13 (Cash.Proof.leaf ⟨0, 1, 1⟩ q14)
                        have q204 := @Cash.Proof.azl (Obj.El q2) q11 (Cash.Proof.node q13 (Cash.Proof.leaf ⟨0, 1, 1⟩ q14))
                        have q205 := Cash.Proof.both _ _ _ _ _ _ _ q200 (Cash.Proof.left1 _ _ _ _ _ q202 q203) q204
                        have q206 := @Cash.Proof.aLeaf (Obj.El q2) q11 Cash.Proof.eps (⟨69314719, 0, 0⟩) (⟨0, 69314718, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q207 := @Cash.Proof.azr (Obj.El q2) q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                        have q208 := @Cash.Proof.aj (Obj.El q2) q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q13 (Cash.Proof.leaf ⟨0, 1, 1⟩ q14))
                        have q209 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q206 q76 q207) q205 q208
                        have q212 := fun (q1 : ¬q3 * q5 ≤ q8) => have q184 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q180 q182 q183) (Cash.Proof.negLE _ _ _ q1) :); have q190 := (Cash.L.negD _ _ 2 q189
                          (Cash.L.negD _ _ 1 q187 (Cash.L.packD _ _ q184)) :); have q197 := (fun (q163 : Cash.L.D (Cash.Proof.node q83 (Cash.Proof.leaf ⟨0, 1, 0⟩ q89)) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q92 q191 q192 q193 _ _ 1 6
                          (@Cash.L.topD (Obj.El q2) q11 q88) (Cash.L.refute _ _ q179) q190 (Cash.L.negD _ _ _ q195 q163) (@Eq.refl Bool true) :); have q198 := (@Cash.L.unpackD (Obj.El q2) q11 (Cash.Proof.node (Cash.Proof.leaf
                          ⟨0, 1, 0⟩ q75) q90) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q195 (Cash.L.refute _ _ q197)) :); have q199 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q162 q198 (@Cash.Proof.both _ _ _ _ _ q90 _ _ _
                          (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.left0 _ _ _ _ q90 _ _ (@Cash.Proof.left0 _ _ _ _ q90 _ _ q194 q155) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _)) :);
                          have q210 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q86 q199 q209 :); have q211 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q47 q210 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q25
                          (@Cash.Proof.both _ _ _ _ q13 _ _ _ _ q81 q171 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)) (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)) :); (Cash.Proof.hfalse q211 :)
                        exact Classical.byContradiction q212))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := NF.dg (k z) * hexp (-fader z)
   have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Ej 0
   let q7 := Ej 50
   let q8 := Tropic.Step.one q5
   have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q7 q8) (@Iff.refl _) q3
   have q10 := Tropic.Step.cmp_link q5 (Scale.v (EjS 50)) q7 q8 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
   let q11 := Ej 75
   let q12 := Q 510000000
   let q13 := Tropic.Op.sub q5 q6 q11
   have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q15 := fader z / 2
   let q16 := Tropic.Op.inv q5 2
   let q17 := Scale.v Ceiling
   let q18 := Tropic.Step.cost q5 q17
   let q19 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q11) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q7) (Tropic.fork q5 3 (fun h => q7)
                                      fun h => q12))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q13) (Tropic.fork q5 6 (fun h => q6) fun h => Tropic.Op.sub q5 q6 q12)) (Tropic.fork q5 8 (fun h => q15) (Tropic.fork q5 9 (fun h =>
                                      fader z) fun h => Tropic.Op.sub q5 (fader z) q11)))) (Tropic.fork q5 15 (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => 2) fun h => q16) (Tropic.fork q5 13 (fun h => Tropic.Op.sub q5 q17 (Scale.v
     (EjS 50))) (Tropic.fork q5 14 (fun h => Scale.v (EjS 50)) fun h => q17))) (Tropic.fork q5 18 (Tropic.fork q5 16 (fun h => Tropic.Op.sub q5 2 (Scale.v (EjS 50))) (Tropic.fork q5 17 (fun h => Tropic.Op.sub q5 q2 q15⁻¹) fun h => q15⁻¹))
     (Tropic.fork q5 19 (fun h => q2) (Tropic.fork q5 20 (fun h => q18) fun h => Tropic.Step.cost q5 q6)))) }
   have q20 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q19 0 q8 23 rfl rfl)
   have q21 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q19 2 _ 23 rfl rfl) (Tropic.Mag.rootMark q5 q7)
   have q22 := Tropic.Mag.ofUnit q5 q19 q7 (Tropic.Pack.spot (Nat.pow 23 0)) q20
   let q24 := Tropic.Step.two q5
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 q13 _ (@Tropic.spot_intro q5 q19 5 q13 23 rfl rfl) q11 _ (Tropic.spot_intro q5 q19 1 q11 23 rfl rfl) q6 _
     (@Tropic.spot_intro q5 q19 6 q6 23 rfl rfl) (@Tropic.Op.subRow q5 q6 q11))) _ (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 7 _ 23 rfl rfl) q12 _ (Tropic.spot_intro q5 q19 4 q12 23 rfl rfl) q6 _
     (@Tropic.spot_intro q5 q19 6 q6 23 rfl rfl) (@Tropic.Op.subRow q5 q6 q12))
   have q29 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q20)
   have q31 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q24 _ q20) 2
   have q32 := Tropic.Mag.ofUnit _ _ q24 _ (Tropic.Mag.negUnit _ _ _ q20)
   have q35 := fun (q33 : Tropic.Good q5 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q33)
   have q40 := Tropic.Op.flipMul q5 (fader z) q16 q15 (Tropic.Op.divRow q5 (fader z) 2)
   have q41 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
   have q42 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q19 8 q15 23 rfl rfl) _ _ (Tropic.spot_intro q5 q19 9 (fader z) 23 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q40 q41)
   have q43 := Tropic.Lin.rzPlus _ _ _ q42 _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 10 _ 23 rfl rfl) q11 _ (Tropic.spot_intro q5 q19 1 q11 23 rfl rfl) _ _ (Tropic.spot_intro q5 q19 9
     (fader z) 23 rfl rfl) (@Tropic.Op.subRow q5 _ q11)))
   have q44 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q19 5 q13 23 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q11 23 rfl rfl) _ _ (Tropic.spot_intro q5 q19 6 q6 23 rfl rfl) (Tropic.Op.subRow q5 q6 q11)
   have q45 := Tropic.Lin.rzPlus _ _ _ q44 _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 7 _ 23 rfl rfl) q12 _ (Tropic.spot_intro q5 q19 4 q12 23 rfl rfl) q6 _
     (Tropic.spot_intro q5 q19 6 q6 23 rfl rfl) (@Tropic.Op.subRow q5 q6 q12)))
   have q46 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q43 _ q45)
   have q49 := Tropic.spot_intro q5 q19 10 (Tropic.Op.sub q5 (fader z) q11) 23 rfl rfl
   have q50 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q11) (@fader_eq z qi1))
   have q53 := fun (q51 : ¬Tropic.Good q5 true false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q12) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q51)
   have q54 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q5 q19 4 q12 23 rfl rfl) (Classical.byContradiction q53)
   have q55 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q6 q12)) (Tropic.Op.eqSub q5 q6 q12) (And.left (And.right (Ej_trigger 0)))
   have q56 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q5 q19 7 _ 23 rfl rfl) (Tropic.Step.of_zero _ _ false q55)
   have q57 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 4)) q54 (Tropic.Pack.spot (Nat.pow 23 7)) q56
   have q58 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q49 q50) _ q57
   have q61 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 50) 75 rfl)
   have q62 := @Iff.mp _ (¬Tropic.Cmp q5 q7 q11 q8) (@Iff.refl _) q61
   have q74 := @Iff.mp _ (Tropic.Good q5 true true q13) (Tropic.Op.leSub q5 q6 q11) (@And.left _ _ (@Ej_trigger _))
   have q75 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q5 q19 5 q13 23 rfl rfl) q74
   have q76 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q75 (Tropic.Pack.spot (Nat.pow 23 7)) (@Tropic.Lin.ofGood q5 q19 _ q12 _ _ _ (@Tropic.spot_intro q5 q19 7 _ 23 rfl rfl)
     (Tropic.Step.of_zero _ _ false q55))
   have q80 := fun (q73 : ¬Tropic.Promo q5 true q12 q11) => have q77 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q11 23 rfl rfl) q73 :); have q78 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q19 _ q12 _ q45)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q77 :); (Tropic.Lin.finish q5 q19 true q12 true (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q5 q19 4 q12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))
                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 23 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.spot
                                                                     (Nat.pow 23 7)))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q76) 0 (@Tropic.checked q5 q19 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q12) (@And.left _ _
     (@Q_large _))) :)
   have q81 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q80)
   have q84 := fun (q82 : Tropic.Good q5 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q12) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q12 true q82)
   have q85 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q5 q19 4 q12 23 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q11 23 rfl rfl) q81 q84 (Tropic.Mag.rootMark q5 q24)
   have q90 := Tropic.spot_intro q5 q19 17 (Tropic.Op.sub q5 q2 q15⁻¹) 23 rfl rfl
   have q91 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q15⁻¹)) (Tropic.Op.leSub q5 q2 (q15⁻¹)) (@And.right _ _ this)
   have q103 := @Iff.mp _ (¬Tropic.Cmp q5 q24 q12 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q104 := Tropic.checked q5 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 23 0)) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot
     (Nat.pow 23 18)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 19)))))))) 23 rfl rfl
   have q108 := Tropic.spot_intro q5 q19 14 (Scale.v (EjS 50)) 23 rfl rfl
   have q110 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q19 11 2 23 rfl rfl) _ _ (Tropic.spot_intro q5 q19 0 q8 23 rfl rfl) _ _ (Tropic.Op.castRow q5 2)
   have q111 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q19 _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.rscale q5 q19 q16 _ (Tropic.spot_intro q5 q19 12 q16 23 rfl rfl) q8 _ (Tropic.spot_intro q5 q19 0 q8 23 rfl rfl) 2 1 q41)) 2) _
     (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 16 _ 23 rfl rfl) _ _ q108 _ _ (Tropic.spot_intro q5 q19 11 2 23 rfl rfl) (@Tropic.Op.subRow q5 _ _))
   have q112 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q110 _ q111)
   have q113 := Tropic.spot_intro q5 q19 16 (Tropic.Op.sub q5 2 (Scale.v (EjS 50))) 23 rfl rfl
   have q114 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v (EjS 50)))) (Tropic.Op.leSub q5 2 (Scale.v (EjS 50))) (Scale.two_le (EjS 50))
   have q117 := fun (q109 : ¬Tropic.Promo q5 true q16 (Scale.v (EjS 50))) => have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q108 q109) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q113 q114) :); (Tropic.Lin.finish q5 q19 true q16 true (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.spot_intro q5 q19 12 q16 23 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                              (Tropic.Pack.spot (Nat.pow 23 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                              (Tropic.Pack.spot (Nat.pow 23 12)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 1)))) 2) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))))
                                                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16)))))
                                                                                              (Tropic.Lin.plus _ _ _ _ _ q112 _ q115) 3 (@Tropic.checked q5 q19 _ 23 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q41) :)
   have q118 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q117)
   have q121 := fun (q119 : Tropic.Good q5 false false q16) => Tropic.Op.scalePos _ _ _ _ q41 (Tropic.Step.of_zero _ _ true q119)
   have q122 := Tropic.Mag.weak _ _ _ _ _ _ q108 _ _ (Tropic.spot_intro q5 q19 0 q8 23 rfl rfl) (@And.left _ _ (@EjS_cmp _)) (Tropic.Step.cmp_link _ q24 _ _ q118 q121) (Tropic.Mag.rootMark q5 q7)
   have q124 := Tropic.spot_intro q5 q19 13 (Tropic.Op.sub q5 q17 (Scale.v (EjS 50))) 23 rfl rfl
   have q125 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q17 _) rfl)
   have q129 := Tropic.Lin.rzPlus _ _ _ q110 _ (@Tropic.Lin.rzTimes q5 q19 _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.rscale q5 q19 q16 _ (Tropic.spot_intro q5 q19 12 q16 23 rfl rfl) q8 _
     (Tropic.spot_intro q5 q19 0 q8 23 rfl rfl) 2 1 q41)) 2)
   have q130 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 _ _ q124 _ _ q108 q17 _ (Tropic.spot_intro q5 q19 15 q17 23 rfl rfl) (@Tropic.Op.subRow q5 q17 _))) _
     (@Tropic.Lin.radd q5 q19 _ _ q113 _ _ q108 _ _ (Tropic.spot_intro q5 q19 11 2 23 rfl rfl) (@Tropic.Op.subRow q5 _ _))
   have q131 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q129 _ q130)
   have q134 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q17 _) rfl)
   have q135 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q124 q134) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q113 q114)
   have q137 := fun (q128 : ¬Tropic.Promo q5 true q16 q17) => have q132 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q19 15 q17 23 rfl rfl) q128 :); have q133 := (Tropic.Lin.plus _ _ _ _ _ q131 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 15))) q132 :); (Tropic.Lin.finish q5 q19 true q16 true (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.spot_intro q5 q19 12 q16 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2))) (Tropic.Pack.times
                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 12)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 1)))) 2))
                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 23 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16)))))
                                                     (Tropic.Lin.plus _ _ _ _ _ q133 _ q135) 3 (@Tropic.checked q5 q19 _ 23 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q41) :)
   have q138 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q137)
   have q140 := fun (q123 : ¬Tropic.Cmp q5 q24 q17 (Scale.v (EjS 50))) => have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q108 q123) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q124 q125) :); have q127 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q19 _ q17 _ (@Tropic.Lin.radd q5 q19 _ _
     (@Tropic.spot_intro q5 q19 13 _ 23 rfl rfl) _ _ q108 q17 _ (Tropic.spot_intro q5 q19 15 q17 23 rfl rfl) (@Tropic.Op.subRow q5 q17 _))) _ q126 :);
     (Tropic.Lin.finish q5 q19 true q17 true (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.spot_intro q5 q19 15 q17 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot
        (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) q127 0
        (@Tropic.checked q5 q19 _ 23 rfl rfl) q138 :)
   have q141 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q137)
   have q142 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 15 q17 23 rfl rfl) _ _ q108 (Classical.byContradiction q140) (Tropic.Step.cmp_link _ q24 _ _ q141 q121) (Tropic.Mag.twoMark q5 q7)
   have q149 := Tropic.checked q5 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 23 0)) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot
     (Nat.pow 23 18)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19)))))))) 23 rfl rfl
   have q155 := Tropic.spot_intro q5 q19 7 (Tropic.Op.sub q5 q6 q12) 23 rfl rfl
   have q156 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ q155 (Tropic.Step.of_zero _ _ true q55)
   have q158 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q80)
   have q163 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q19 21 _ 23 rfl rfl) (Tropic.Mag.rootMark q5 q6)
   have q164 := Tropic.Mag.ofUnit _ _ q6 _ q20
   have q166 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 _ _ q155 q12 _ (Tropic.spot_intro q5 q19 4 q12 23 rfl rfl) q6 _ (Tropic.spot_intro q5 q19 6 q6 23 rfl rfl) (@Tropic.Op.subRow q5 q6 q12)))
   have q170 := fun (q165 : ¬Tropic.Promo q5 true q12 q6) => have q167 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q19 6 q6 23 rfl rfl) q165 :); have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 6))) q167 (Tropic.Pack.spot (Nat.pow 23 7)) (@Tropic.Lin.ofGood q5 q19 _ q12 _ _ _ q155 (Tropic.Step.of_zero _ _ false q55)) :);
     (Tropic.Lin.finish q5 q19 true q12 true (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q5 q19 4 q12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7))
        (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.spot (Nat.pow 23 7))))
        (Tropic.Lin.plus _ _ _ _ _ q166 _ q168) 0 (@Tropic.checked q5 q19 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q12) (@And.left _ _ (@Q_large _))) :)
   have q171 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q170)
   have q172 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q5 q19 6 q6 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 21 _ 23 rfl rfl) (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_link _ q24 _ _ q171 q84) (Tropic.Mag.twoMark q5 q6)
   have q176 := fun (q162 : Tropic.Cmp q5 q24 q7 q12) => have q173 := (Tropic.Mag.plus _ _ _ _ q172 _ (@Tropic.Mag.plus q5 q19 q6 _ (@Tropic.Mag.weak q5 q19 q6 q24 q12 _ (Tropic.spot_intro q5 q19 4 q12 23 rfl rfl) q6 _
     (Tropic.spot_intro q5 q19 6 q6 23 rfl rfl) q171 q84 (Tropic.Mag.twoMark q5 q6)) _ (@Tropic.Mag.weak q5 q19 q6 q24 q7 _ (Tropic.spot_intro q5 q19 3 q7 23 rfl rfl) q12 _ (Tropic.spot_intro q5 q19 4 q12 23 rfl rfl) q162
     (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q5 q6))) :); have q174 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q164 _ q163) _ q173 :); have q175 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q19 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q5 q19 3 q7 23 rfl rfl) q9 q10 _ q174 (@Tropic.checked q5 q19 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q175 :)
   have q177 := Tropic.Mag.strong _ _ q7 _ _ _ (Tropic.spot_intro q5 q19 4 q12 23 rfl rfl) _ _ (Tropic.spot_intro q5 q19 3 q7 23 rfl rfl) q176 q84
   have q180 := Tropic.checked q5 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))))) 23 rfl rfl
   have q182 := fun (q1 : ¬Scale.Tiny Ceiling q2) => have q28 := (fun (q27 : ¬Tropic.Cmp q5 q17 q8 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q97 := (fun (q94 : Tropic.Good q5 true true q2) =>
     have q95 := (Tropic.Step.sign_zero q5 q2 (@And.left _ _ this) q94 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q10 q95 :) :); have q99 := (fun (q88 : ¬Tropic.Cmp q5 q24 q2 q15⁻¹) =>
     have q89 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q19 18 (q15⁻¹) 23 rfl rfl) q88 :); have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))) q89 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q90 q91) :); have q93 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q19 _ q2 _ (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 17 _ 23 rfl rfl) _ _
     (Tropic.spot_intro q5 q19 18 (q15⁻¹) 23 rfl rfl) q2 _ (Tropic.spot_intro q5 q19 19 q2 23 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q92 :); (Tropic.Lin.finish q5 q19 true q2 true (Tropic.Pack.spot (Nat.pow 23 19))
     (Tropic.spot_intro q5 q19 19 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))))) q93 0 (@Tropic.checked q5 q19 _ 23 rfl rfl) q97 :) :); have q100 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q28) q10 :); have q101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 19 q2 23 rfl rfl) _ _ (Tropic.spot_intro q5 q19 18 (q15⁻¹) 23 rfl rfl) (Classical.byContradiction q99) q100
     (Tropic.Mag.rootMark q5 q24) :); have q151 := (fun (q26 : Tropic.Cmp q5 q24 q11 q13) => have q65 := (fun (q60 : Tropic.Good q5 true false q13) => have q63 := (Tropic.Step.sign_zero _ _ q60 (@Iff.mp _ _ (@Tropic.Op.leSub q5 q6 q11)
     (@And.left _ _ (@Ej_trigger _))) :); (Tropic.Step.cmp_link _ _ _ _ q26 (Tropic.Step.cmp_z _ _ _ _ q62) q63 :) :); have q67 := (fun (q39 : ¬Tropic.Promo q5 true q13 q15) => have q47 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q5 q19 8 q15 23 rfl rfl) q39 :); have q48 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q47 2 :); have q59 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q46 _ q48) _ q58 :); (Tropic.Lin.finish q5 q19 true q13 false (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q5 q19 5 q13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 8)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 1))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot
     (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 6))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot
     (Nat.pow 23 7))))) q59 0 (@Tropic.checked q5 q19 _ 23 rfl rfl) q65 :) :); have q68 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q67) :); have q69 := (Tropic.Step.cmp_link _ _ _ _ q26 (Tropic.Step.cmp_z _ _ _ _ q62) :);
     have q70 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q19 8 q15 23 rfl rfl) _ _ (Tropic.spot_intro q5 q19 18 (q15⁻¹) 23 rfl rfl) rfl (Tropic.Step.cmp_link _ q24 _ _ q68 q69) :); have q71 := (Tropic.Mag.ofUnit _ _ q24 _
     (Tropic.Mag.negUnit _ _ _ q70) :); have q86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q11 23 rfl rfl) _ _ (Tropic.spot_intro q5 q19 5 q13 23 rfl rfl) q26 (Tropic.Step.cmp_z _ _ _ _ q62)
     (Tropic.Mag.rootMark q5 q24) :); have q87 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q5 q19 5 q13 23 rfl rfl) _ _ (Tropic.spot_intro q5 q19 8 q15 23 rfl rfl) q68 q69 (Tropic.Mag.rootMark q5 q24) :);
     have q102 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q85 _ q86) _ (Tropic.Mag.plus _ _ _ _ q87 _ q101) :); have q106 := (fun (q30 : Tropic.Cmp q5 q24 q18 q8) => have q36 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q19 20 q18 23 rfl rfl) _ _ (Tropic.spot_intro q5 q19 0 q8 23 rfl rfl) q30 q35 (Tropic.Mag.rootMark q5 q24) :); have q37 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q19 20 q18 23 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q32 _ q36) (@Tropic.checked q5 q19 _ 23 rfl rfl) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q5 q19 19 q2 23 rfl rfl)
     (Classical.byContradiction q28) q10 q37 :); have q72 := (Tropic.Mag.plus _ _ _ _ q31 _ (Tropic.Mag.plus _ _ _ _ q38 _ q71) :); have q105 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q8 23 rfl rfl) _ _
     (Tropic.spot_intro q5 q19 4 q12 23 rfl rfl) q103 q10 _ (Tropic.Mag.plus _ _ _ _ q72 _ q102) q104 :); (Tropic.Mag.finish _ _ q105 :) :); have q107 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q5 q19 20 q18 23 rfl rfl) _ _
     (Tropic.spot_intro q5 q19 15 q17 23 rfl rfl) (Tropic.Step.cost_ub _ _ q106) q35 (Tropic.Mag.twoMark q5 q7) :); have q143 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q29 _ q107) _ (Tropic.Mag.plus _ _ _ _ q122 _ q142) :);
     have q144 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q19 20 q18 23 rfl rfl) _ q143 (@Tropic.checked q5 q19 _ 23 rfl rfl) :); have q145 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q8 23 rfl rfl) _ _
     (Tropic.spot_intro q5 q19 19 q2 23 rfl rfl) (Classical.byContradiction q28) q10 q144 :); have q146 := (Tropic.Mag.plus _ _ _ _ q145 _ (@Tropic.Mag.ofUnit q5 q19 q7 _ (Tropic.Mag.negUnit _ _ _ q70)) :);
     have q147 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q22 2) _ q146 :); have q148 := (Tropic.Mag.plus _ _ _ _ q147 _ (@Tropic.Mag.plus q5 q19 q7 _ (@Tropic.Mag.weak q5 q19 q7 q24 q11 _
     (Tropic.spot_intro q5 q19 1 q11 23 rfl rfl) q13 _ (Tropic.spot_intro q5 q19 5 q13 23 rfl rfl) q26 (Tropic.Step.cmp_z _ _ _ _ q62) (Tropic.Mag.twoMark q5 q7)) _ (@Tropic.Mag.plus q5 q19 q7 _ (@Tropic.Mag.weak q5 q19 q7 q24 q13 _
     (Tropic.spot_intro q5 q19 5 q13 23 rfl rfl) q15 _ (Tropic.spot_intro q5 q19 8 q15 23 rfl rfl) q68 q69 (Tropic.Mag.twoMark q5 q7)) _ (@Tropic.Mag.weak q5 q19 q7 q24 q2 _ (Tropic.spot_intro q5 q19 19 q2 23 rfl rfl) _ _
     (Tropic.spot_intro q5 q19 18 (q15⁻¹) 23 rfl rfl) (Classical.byContradiction q99) q100 (Tropic.Mag.twoMark q5 q7)))) :); have q150 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q8 23 rfl rfl) _ _
     (Tropic.spot_intro q5 q19 1 q11 23 rfl rfl) q62 q10 _ q148 q149 :); (Tropic.Mag.finish _ _ q150 :) :); have q152 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q19 5 q13 23 rfl rfl) q151 :);
     have q153 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q25) (Tropic.Pack.spot (Nat.pow 23 5)) q152 :); have q160 := (fun (q23 : ¬Tropic.Cmp q5 q24 q11 q12) => have q154 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q5 q19 4 q12 23 rfl rfl) q23 :); have q157 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q154 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q156 :);
     (Tropic.Lin.finish q5 q19 true q11 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q5 q19 1 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))
     (Tropic.Lin.plus _ _ _ _ _ q153 _ q157) 0 (@Tropic.checked q5 q19 _ 23 rfl rfl) q158 :) :); have q161 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q11 23 rfl rfl) _ _ (Tropic.spot_intro q5 q19 4 q12 23 rfl rfl)
     (Classical.byContradiction q160) (Tropic.Step.cmp_z _ _ _ _ q62) (Tropic.Mag.twoMark q5 q7) :); have q178 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q19 q7 _ q7 _ (@Tropic.spot_intro q5 q19 3 q7 23 rfl rfl) _ _
     (@Tropic.spot_intro q5 q19 2 _ 23 rfl rfl) (@Tropic.Step.cost_lb q5 q7) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.twoMark q5 q7)) _ (Tropic.Mag.plus _ _ _ _ q161 _ q177) :); have q179 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q22 _ q21) _ q178 :); have q181 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q11 23 rfl rfl) q62 q10 _ q179 q180 :);
     (Tropic.Mag.finish _ _ q181 :)
   exact Classical.byContradiction q182)

def tax (D : ℝˢ) :=
  (s.m z.n : ℝˢ) * s.ell + D * s.m z.n * hexp (-z.fader)

set_option maxHeartbeats 4000000 in
lemma tax_value (hs : s.Mod Ceiling) {D} (hD : |D| ≤ z.k.dg) :
    tax z s D / z.n =ₐ[Ceiling.v] s.mu := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q1 : (Hy ℝ) := hnatCast (Slot.m s (n z))
   let q2 := hexp (-fader z)
   let q3 := D * q2
   have q4 := (by ring : ((q1 * Slot.ell s + D * q1 * q2) / hnatCast (n z) = q1 / hnatCast (n z) * Slot.ell s + q1 / hnatCast (n z) * q3))
   let q5 := dep z s
   let q6 := q5 * Slot.ell s
   let q7 := q5 * q3
   let q8 := q6 + q7
   have q9 := @id ((q1 * Slot.ell s + D * q1 * q2) / hnatCast (n z) = q8) q4
   let q10 := Scale.v Ceiling
   have q11 := @congrArg _ Prop _ _ (fun _a => AlmostEq q10 _a (Slot.mu s)) (@id (tax z s D / hnatCast (n z) = q8) q9)
   have q14 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q15 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q14 }
   let q16 := HB.ell (Slot.I s)
   let q17 := NF.dg (k z)
   let q18 := Tropic.Step.one q15
   let q19 := q8 - Slot.mu s
   let q20 := q5 - Slot.t s
   let q21 := Tropic.Op.sub q15 q18 q17
   let q22 := Tropic.Op.sub q15 q18 q16
   let q23 := q5 * Slot.ell s - Slot.t s * Slot.ell s
   let q24 := Tropic.Step.zero q15
   let q25 : (Tropic.Basis q15) := { base := 25, env := Tropic.fork q15 11 (Tropic.fork q15 5 (Tropic.fork q15 2 (Tropic.fork q15 0 (fun h => q17 * q2) (Tropic.fork q15 1 (fun h => q18) fun h => D)) (Tropic.fork q15 3 (fun h => q2)
                                       (Tropic.fork q15 4 (fun h => q3) fun h => q5))) (Tropic.fork q15 8 (Tropic.fork q15 6 (fun h => q7) (Tropic.fork q15 7 (fun h => q19) fun h => q17)) (Tropic.fork q15 9 (fun h => q20)
                                       (Tropic.fork q15 10 (fun h => q21) fun h => q22)))) (Tropic.fork q15 17 (Tropic.fork q15 14 (Tropic.fork q15 12 (fun h => q16) (Tropic.fork q15 13 (fun h => q6) fun h => q8)) (Tropic.fork q15 15
     (fun h => Slot.t s * Slot.ell s) (Tropic.fork q15 16 (fun h => q23) fun h => Slot.t s))) (Tropic.fork q15 20 (Tropic.fork q15 18 (fun h => Tropic.Op.neg q15 D) (Tropic.fork q15 19 (fun h => q24) fun h =>
     Tropic.Op.sub q15 |D| (Tropic.Op.neg q15 D))) (Tropic.fork q15 21 (fun h => |D|) (Tropic.fork q15 22 (fun h => Tropic.Op.sub q15 |D| q17) fun h => Tropic.Op.sub q15 |D| D)))) }
   have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q15 q25 11 q22 25 rfl rfl) _ _ (Tropic.spot_intro q15 q25 12 q16 25 rfl rfl) _ _ (Tropic.spot_intro q15 q25 1 q18 25 rfl rfl) (Tropic.Op.subRow q15 q18 q16)
   have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q15 q25 10 q21 25 rfl rfl) _ _ (Tropic.spot_intro q15 q25 8 q17 25 rfl rfl) _ _ (Tropic.spot_intro q15 q25 1 q18 25 rfl rfl) (Tropic.Op.subRow q15 q18 q17)
   have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q26) _ q27
   have q33 := fun (q31 : ¬Tropic.Good q15 true false q22) => @Iff.mp (q16 < 1) _ (Tropic.Op.ltNot q15 q16 q18) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q15 q18 q16) (@Tropic.Step.sign_cover q15 q22 q31))
   have q34 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q15 q25 11 q22 25 rfl rfl) (Classical.byContradiction q33)
   have q35 := @Iff.mp (1 ≤ q17) (Tropic.Good q15 true true q21) (Tropic.Op.leSub q15 q18 q17) (NF.dg_ge (k z))
   have q36 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q15 q25 10 q21 25 rfl rfl) q35
   have q37 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 11)) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) q36
   have q39 := fun (q13 : ¬Tropic.Promo q15 true q16 q17) => have q29 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q25 8 q17 25 rfl rfl) q13 :); have q30 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q28)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q29 :); (Tropic.Lin.finish q15 q25 true q16 true (Tropic.Pack.spot (Nat.pow 25 12)) (@Tropic.spot_intro q15 _ 12 q16 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 25 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 25 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 25 10))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q37) 0 (@Tropic.checked q15 q25 _ 25 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q15 q24 q16) (@HB.ell_pos _)) :)
   have q40 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q39)
   have q43 := fun (q41 : Tropic.Good q15 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q15 true true q16) (Tropic.Op.ltNot q15 q24 q16) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q15 q16 true q41)
   let q44 := Tropic.Step.two q15
   have q47 := Tropic.spot_intro q15 q25 15 (Slot.t s * Slot.ell s) 25 rfl rfl
   have q48 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q15 q25 7 q19 25 rfl rfl) _ _ q47 _ _ (Tropic.spot_intro q15 q25 14 q8 25 rfl rfl) (Tropic.Op.subRow q15 q8 (Slot.t s * Slot.ell s))
   have q49 := Tropic.Lin.rzPlus _ _ _ q48 _ (@Tropic.Lin.rzNeg q15 q25 _ (@Tropic.Lin.radd q15 q25 q23 _ (@Tropic.spot_intro q15 q25 16 q23 25 rfl rfl) _ _ q47 q6 _ (@Tropic.spot_intro q15 q25 13 q6 25 rfl rfl)
     (@Tropic.Op.subRow q15 q6 _)))
   have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q15 q25 _ (@Tropic.Lin.radd q15 q25 q6 _ (@Tropic.spot_intro q15 q25 13 q6 25 rfl rfl) q7 _ (@Tropic.spot_intro q15 q25 6 q7 25 rfl rfl) q8 _
     (@Tropic.spot_intro q15 q25 14 q8 25 rfl rfl) rfl)) _ q49
   have q54 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
   have q55 := @Iff.mp _ (¬Tropic.Cmp q15 (Ej 0) (Ej 50) q18) (@Iff.refl _) q54
   have q56 := Tropic.Step.cmp_link q15 (Scale.v (EjS 50)) (Ej 50) q18 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q55)
   have q58 := Tropic.spot_intro q15 ({ base := 7, env := Tropic.fork q15 0 (fun h => q18) (Tropic.fork q15 1 (fun h => q16) fun h => q22) }) 2 q22 7 rfl rfl
   have q59 := Tropic.spot_intro q15 ({ base := 7, env := Tropic.fork q15 0 (fun h => q18) (Tropic.fork q15 1 (fun h => q16) fun h => q22) }) 1 q16 7 rfl rfl
   have q60 := Tropic.spot_intro q15 ({ base := 7, env := Tropic.fork q15 0 (fun h => q18) (Tropic.fork q15 1 (fun h => q16) fun h => q22) }) 0 q18 7 rfl rfl
   have q61 := Tropic.Lin.radd _ _ _ _ q58 _ _ q59 _ _ q60 (Tropic.Op.subRow q15 q18 q16)
   have q62 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzNeg _ _ _ q61)
   have q63 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ q58 (Classical.byContradiction q33)
   have q66 := fun (q57 : ¬Tropic.Cmp q15 q44 q16 q18) => have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q60 q57) (Tropic.Pack.spot (Nat.pow 7 2)) q63 :);
     (Tropic.Lin.finish q15 ({ base := 7, env := Tropic.fork q15 0 (fun h => q18) (Tropic.fork q15 1 (fun h => q16) fun h => q22) }) true q16 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q15 _ 1 q16 7 rfl rfl) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 7 0))) (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q64) 0 (@Tropic.checked q15 _ _ 7 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q15 q24 q16) (HB.ell_pos (Slot.I s))) :)
   have q67 := Tropic.Mag.weak _ _ _ _ _ _ q59 _ _ q60 (Classical.byContradiction q66) q43 (Tropic.Mag.twoMark q15 q10)
   have q69 := fun (q53 : ¬Grow q10 (Slot.ell s) 1) => have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q15 _ 0 q18 7 rfl rfl) _ _ (@Tropic.spot_intro q15 _ 1 q16 7 rfl rfl) q53 q56 _ q67
     (@Tropic.checked q15 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :)
   have q70 := @AlmostEq.mul_right _ _ _ q14 _ _ _ _ (dep_eq z s) (Classical.byContradiction q69)
   have q71 := @Iff.mp _ (¬Tropic.Cmp q15 q10 q18 q23) (@Iff.refl _) q70
   have q86 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q15 q25 1 q18 25 rfl rfl)
   have q87 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q86)
   have q98 := Tropic.Lin.ofZero _ _ false q5 _ (@Tropic.Lin.rzNeg q15 q25 _ (@Tropic.Lin.radd q15 q25 q20 _ (Tropic.spot_intro q15 q25 9 q20 25 rfl rfl) _ _ (@Tropic.spot_intro q15 q25 17 _ 25 rfl rfl) q5 _
     (Tropic.spot_intro q15 q25 5 q5 25 rfl rfl) (@Tropic.Op.subRow q15 q5 _)))
   have q99 := Tropic.spot_intro q15 q25 17 (Slot.t s) 25 rfl rfl
   have q103 := fun (q101 : Tropic.Good q15 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q15 true true (Slot.t s)) (Tropic.Op.ltNot q15 q24 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q15 (Slot.t s) true q101)
   have q104 := Tropic.Mag.weak _ _ _ _ _ _ q99 _ _ (Tropic.spot_intro q15 q25 1 q18 25 rfl rfl) (And.right (@And.right _ _ hs)) q103 (Tropic.Mag.rootMark q15 q10)
   have q107 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q15 q25 _ (@Tropic.Lin.radd q15 q25 _ _ (@Tropic.spot_intro q15 q25 23 _ 25 rfl rfl) D _ (Tropic.spot_intro q15 q25 2 D 25 rfl rfl) _ _ (@Tropic.spot_intro q15 q25 21 _ 25 rfl rfl)
     (@Tropic.Op.subRow q15 _ D))) _ (@Tropic.Lin.radd q15 q25 _ _ (@Tropic.spot_intro q15 q25 22 _ 25 rfl rfl) q17 _ (Tropic.spot_intro q15 q25 8 q17 25 rfl rfl) _ _ (@Tropic.spot_intro q15 q25 21 _ 25 rfl rfl)
     (@Tropic.Op.subRow q15 _ q17))
   have q108 := Tropic.Lin.rzPlus _ _ _ q107 _ (@Tropic.Lin.rzPlus q15 q25 _ q26 _ (@Tropic.Lin.rzNeg q15 q25 _ q27))
   have q110 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzNeg q15 q25 _ (@Tropic.Lin.radd q15 q25 q20 _ (Tropic.spot_intro q15 q25 9 q20 25 rfl rfl) _ _ q99 q5 _ (Tropic.spot_intro q15 q25 5 q5 25 rfl rfl)
     (@Tropic.Op.subRow q15 q5 _)))
   have q113 := fun (q111 : ¬Tropic.Good q15 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q15 true true (Slot.t s)) (Tropic.Op.ltNot q15 q24 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q111)
   have q114 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q99 (Classical.byContradiction q113)
   have q117 := Tropic.Lin.ofZero _ _ true (Slot.t s) _ (@Tropic.Lin.rzNeg q15 q25 _ (@Tropic.Lin.radd q15 q25 q20 _ (Tropic.spot_intro q15 q25 9 q20 25 rfl rfl) _ _ q99 q5 _ (Tropic.spot_intro q15 q25 5 q5 25 rfl rfl)
     (@Tropic.Op.subRow q15 q5 _)))
   have q142 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q15 q25 12 q16 25 rfl rfl) _ _ (Tropic.spot_intro q15 q25 8 q17 25 rfl rfl) q40 q43 (Tropic.Mag.twoMark q15 q10)
   have q163 := fun (q161 : ¬Tropic.Good q15 true false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q15 true true q16) (Tropic.Op.ltNot q15 q24 q16) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q161)
   have q171 := Tropic.spot_intro q15 q25 23 (Tropic.Op.sub q15 |D| D) 25 rfl rfl
   have q172 := Tropic.Lin.ofGood _ _ true D false _ _ q171 (Tropic.Op.maxX q15 D (Tropic.Op.neg q15 D))
   have q181 := fun (q179 : Tropic.Good q15 true true q22) => @Iff.mp (q16 < 1) _ (Tropic.Op.ltNot q15 q16 q18) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q15 q18 q16) q179)
   have q183 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q15 q25 10 q21 25 rfl rfl) q35
   have q185 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q15 q25 12 q16 25 rfl rfl) (Classical.byContradiction q163)
   have q186 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q15 q25 _ q22 _ q28) (Tropic.Pack.spot (Nat.pow 25 12)) q185
   have q187 := Tropic.checked q15 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.spot
     (Nat.pow 25 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 11))) 1))) 25 rfl rfl
   have q189 := fun (q178 : ¬Tropic.Cmp q15 q44 q22 q17) => have q182 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q15 q25 8 q17 25 rfl rfl) q178 :); have q184 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 8))) q182 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) q183 :); (Tropic.Lin.finish q15 q25 true q22 true (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.spot_intro q15 q25 11 q22 25 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot
                                                                                             (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10))
                                                                                             (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))))
                                                                                             (Tropic.Lin.plus _ _ _ _ _ q186 _ q184) 0 q187 q181 :)
   have q193 := fun (q190 : Tropic.Good q15 false false q22) => have q191 := (@Iff.mpr _ (Tropic.Good q15 true true q22) (Tropic.Op.leSub q15 q18 q16) (Tropic.Step.of_zero _ _ true q190) :);
     (@Iff.mp (q16 < 1) _ (Tropic.Op.ltNot q15 q16 q18) (Slot.ell_lt s) q191 :)
   have q194 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q25 11 q22 25 rfl rfl) _ _ (Tropic.spot_intro q15 q25 8 q17 25 rfl rfl) (Classical.byContradiction q189) q193 (Tropic.Mag.twoMark q15 q10)
   have q202 := Tropic.spot_intro q15 q25 22 (Tropic.Op.sub q15 |D| q17) 25 rfl rfl
   have q203 := @Iff.mp _ (Tropic.Good q15 true true (Tropic.Op.sub q15 |D| q17)) (Tropic.Op.leSub q15 (|D|) q17) hD
   have q208 := Tropic.spot_intro q15 q25 18 (Tropic.Op.neg q15 D) 25 rfl rfl
   have q209 := Tropic.Lin.radd _ _ _ _ q208 _ _ (Tropic.spot_intro q15 q25 2 D 25 rfl rfl) _ _ (Tropic.spot_intro q15 q25 19 q24 25 rfl rfl) (Tropic.Op.negRow q15 D)
   have q210 := Tropic.Lin.rzPlus _ _ _ q209 _ (@Tropic.Lin.rzNeg q15 q25 _ (@Tropic.Lin.radd q15 q25 _ _ (@Tropic.spot_intro q15 q25 20 _ 25 rfl rfl) _ _ q208 _ _ (@Tropic.spot_intro q15 q25 21 _ 25 rfl rfl) (@Tropic.Op.subRow q15 _ _)))
   have q211 := Tropic.Lin.rzPlus _ _ _ q210 _ (@Tropic.Lin.rzPlus q15 q25 _ (@Tropic.Lin.radd q15 q25 _ _ q202 q17 _ (Tropic.spot_intro q15 q25 8 q17 25 rfl rfl) _ _ (@Tropic.spot_intro q15 q25 21 _ 25 rfl rfl)
     (@Tropic.Op.subRow q15 _ q17)) _ (@Tropic.Lin.rzPlus q15 q25 _ q26 _ (@Tropic.Lin.rzNeg q15 q25 _ q27)))
   have q212 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q24)
   have q213 := Tropic.Lin.ofGood _ _ _ D _ _ _ (Tropic.spot_intro q15 q25 19 q24 25 rfl rfl) q212
   have q216 := Tropic.Lin.ofGood _ _ true D false _ _ (@Tropic.spot_intro q15 q25 20 _ 25 rfl rfl) (Tropic.Op.maxY q15 D (Tropic.Op.neg q15 D))
   have q217 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 20)) q216 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22))) (Tropic.Lin.ofGood _ _ _ D _ _ _ q202 q203)
   have q229 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q15 q25 11 q22 25 rfl rfl) (Classical.byContradiction q33)
   have q231 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q15 q25 12 q16 25 rfl rfl) (Classical.byContradiction q163)
   have q232 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q15 q25 _ q21 _ q28) (Tropic.Pack.spot (Nat.pow 25 12)) q231
   have q233 := Tropic.checked q15 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.spot
     (Nat.pow 25 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 10)) 1))) 25 rfl rfl
   have q303 := Tropic.spot_intro q15 q25 0 (q17 * q2) 25 rfl rfl
   have q304 := @Iff.mp _ (¬Tropic.Cmp q15 q10 q18 (q17 * q2)) (@Iff.refl _) (@glitter_decay _ qi1)
   have q305 := Tropic.checked q15 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))))))) 25 rfl rfl
   have q307 := fun (q12 : ¬AlmostEq q10 q8 (Slot.mu s)) => have q73 := (fun (q72 : ¬Tropic.Cmp q15 q10 q18 q19) => q12 (@Iff.mpr _ _ (@Iff.refl _) q72) :); have q74 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q73) q56 :);
     have q76 := (fun (q52 : Tropic.Cmp q15 q44 q19 q23) => have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q25 16 q23 25 rfl rfl) _ _ (Tropic.spot_intro q15 q25 1 q18 25 rfl rfl) q71
     (Tropic.Step.cmp_link _ _ _ _ q52 q74) _ (@Tropic.Mag.plus q15 q25 q10 _ (@Tropic.Mag.weak q15 q25 q10 q10 q18 _ (Tropic.spot_intro q15 q25 1 q18 25 rfl rfl) q19 _ (Tropic.spot_intro q15 q25 7 q19 25 rfl rfl)
     (Classical.byContradiction q73) q56 (@Tropic.Mag.rootMark q15 q10)) _ (@Tropic.Mag.weak q15 q25 q10 q44 q19 _ (Tropic.spot_intro q15 q25 7 q19 25 rfl rfl) q23 _ (Tropic.spot_intro q15 q25 16 q23 25 rfl rfl) q52 q74
     (Tropic.Mag.twoMark q15 q10))) (@Tropic.checked q15 q25 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :) :); have q77 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q15 q25 16 q23 25 rfl rfl) q76 :); have q81 := (fun
     (q46 : ¬Tropic.Cmp q15 q44 q19 q7) => have q51 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q15 q25 6 q7 25 rfl rfl) q46 :); have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 6)) q51
     (Tropic.Pack.spot (Nat.pow 25 16)) q77 :); have q79 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q19 _ q50) _ q78 :); (Tropic.Lin.finish q15 q25 false q19 false (Tropic.Pack.spot (Nat.pow 25 7))
     (Tropic.spot_intro q15 q25 7 q19 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 16)) (Tropic.Pack.spot (Nat.pow 25 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot
     (Nat.pow 25 16)))) q79 0 (@Tropic.checked q15 q25 _ 25 rfl rfl) q74 :) :); have q84 := (fun (q45 : Tropic.Good q15 false false q2) => have q82 := (Tropic.Step.prod_right q15 q5 q3 q7 rfl (Tropic.Step.prod_right q15 D q2 q3 rfl q45) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q74 q82 :) :); have q85 := (Tropic.Step.prod_nz q15 q17 q2 (q17 * q2) rfl (Tropic.Step.cmp_link _ q44 _ _ q40 q43) q84 :); have q90 := (fun
     (q88 : Tropic.Good q15 false false q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q74 (Tropic.Step.prod_right q15 q5 q3 q7 rfl q88) :); have q91 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q15 q25 2 D 25 rfl rfl) _ _ (Tropic.spot_intro q15 q25 3 q2 25 rfl rfl) _ _ (Tropic.spot_intro q15 q25 4 q3 25 rfl rfl) rfl q90 :); have q92 := (Tropic.Mag.ofUnit _ _ q10 _ q91 :);
     have q93 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q25 1 q18 25 rfl rfl) _ _ (Tropic.spot_intro q15 q25 7 q19 25 rfl rfl) (Classical.byContradiction q73) q56 (Tropic.Mag.rootMark q15 q10) :);
     have q94 := (Tropic.Mag.ofUnit _ _ q10 _ (@Tropic.Mag.negUnit q15 q25 _ (@Tropic.Mag.ofMul q15 q25 q17 _ (Tropic.spot_intro q15 q25 8 q17 25 rfl rfl) q2 _ (Tropic.spot_intro q15 q25 3 q2 25 rfl rfl) _ _
     (@Tropic.spot_intro q15 q25 0 _ 25 rfl rfl) rfl q85)) :); have q95 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 q25 q10 _ (@Tropic.Mag.ofMul q15 q25 q5 _ (@Tropic.spot_intro q15 q25 5 q5 25 rfl rfl) q3 _
     (Tropic.spot_intro q15 q25 4 q3 25 rfl rfl) q7 _ (Tropic.spot_intro q15 q25 6 q7 25 rfl rfl) rfl (@Tropic.Step.cmp_link q15 q44 q19 q7 (Classical.byContradiction q81) q74))) _ (Tropic.Mag.plus _ _ _ _ q93 _ q94) :);
     have q96 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q87 _ q92) _ q95 :); have q105 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q25 7 q19 25 rfl rfl) _ _ (Tropic.spot_intro q15 q25 6 q7 25 rfl rfl)
     (Classical.byContradiction q81) q74 (Tropic.Mag.twoMark q15 q10) :); have q125 := (fun (q122 : Tropic.Good q15 false false D) => have q123 := (Tropic.Step.prod_right q15 q5 q3 q7 rfl (Tropic.Step.prod_left q15 D q2 q3 rfl q122) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q74 q123 :) :); have q129 := (fun (q127 : Tropic.Good q15 false false q5) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q74
     (Tropic.Step.prod_left q15 q5 q3 q7 rfl q127) :); have q169 := (fun (q109 : Tropic.Cmp q15 q44 D q16) => have q126 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q25 2 D 25 rfl rfl) _ _
     (Tropic.spot_intro q15 q25 12 q16 25 rfl rfl) q109 q125 (Tropic.Mag.twoMark q15 q10) :); have q134 := (fun (q121 : Tropic.Cmp q15 q44 q5 (Slot.t s)) => have q130 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q15 q25 5 q5 25 rfl rfl) _ _ q99 q121 q129 (Tropic.Mag.twoMark q15 q10) :); have q131 := (Tropic.Mag.plus _ _ _ _ q105 _ (Tropic.Mag.plus _ _ _ _ q126 _ q130) :); have q132 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q15 q25 q10 _ q104 _ (@Tropic.Mag.weak q15 q25 q10 q44 q16 _ (Tropic.spot_intro q15 q25 12 q16 25 rfl rfl) q17 _ (Tropic.spot_intro q15 q25 8 q17 25 rfl rfl) q40 q43 (Tropic.Mag.twoMark q15 q10))) _ q131 :);
     have q133 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q15 q25 0 _ 25 rfl rfl) _ _ (Tropic.spot_intro q15 q25 1 q18 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@glitter_decay z qi1)) q85 _ (Tropic.Mag.plus _ _ _ _ q96 _ q132)
     (@Tropic.checked q15 q25 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q133 :) :); have q145 := (fun (q119 : ¬Tropic.Good q15 true true q5) => have q139 := (fun (q120 : ¬Tropic.Promo q15 true q5 q20) =>
     have q135 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q25 9 q20 25 rfl rfl) q120 :); have q136 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 17)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q99 q134) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q135 :); have q137 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q15 q25 _ q5 _ (@Tropic.Lin.radd q15 q25 q20 _
     (Tropic.spot_intro q15 q25 9 q20 25 rfl rfl) _ _ q99 q5 _ (Tropic.spot_intro q15 q25 5 q5 25 rfl rfl) (@Tropic.Op.subRow q15 q5 _))) _ q136 :); (Tropic.Lin.finish q15 q25 true q5 true (Tropic.Pack.spot (Nat.pow 25 5))
     (Tropic.spot_intro q15 q25 5 q5 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) q137 0 (@Tropic.checked q15 q25 _ 25 rfl rfl) q119 :) :); have q140 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q139) :); have q141 := (Tropic.Mag.strong _ _ q10 _ _ _ (Tropic.spot_intro q15 q25 9 q20 25 rfl rfl) _ _ (Tropic.spot_intro q15 q25 1 q18 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (dep_eq z s))
     (Tropic.Step.cmp_link _ q44 _ _ q140 q129) :); have q143 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q141 _ q142) _ (@Tropic.Mag.plus q15 q25 q10 _ q105 _ (@Tropic.Mag.plus q15 q25 q10 _ q126 _
     (@Tropic.Mag.weak q15 q25 q10 q44 q5 _ (Tropic.spot_intro q15 q25 5 q5 25 rfl rfl) q20 _ (Tropic.spot_intro q15 q25 9 q20 25 rfl rfl) q140 q129 (Tropic.Mag.twoMark q15 q10)))) :); have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q15 q25 0 _ 25 rfl rfl) _ _ (Tropic.spot_intro q15 q25 1 q18 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@glitter_decay z qi1)) q85 _ (Tropic.Mag.plus _ _ _ _ q96 _ q143) (@Tropic.checked q15 q25 _ 25 rfl rfl) :);
     (Tropic.Mag.finish _ _ q144 :) :); have q147 := (fun (q118 : Tropic.Promo q15 true (Slot.t s) q5) => Tropic.Step.promo_sign _ _ _ _ q118 (Classical.byContradiction q145) :); have q148 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q15 q25 5 q5 25 rfl rfl) q147 :); have q152 := (fun (q116 : ¬Tropic.Promo q15 false (Slot.t s) q20) => have q149 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q25 9 q20 25 rfl rfl) q116 :);
     have q150 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) q148 (Tropic.Pack.spot (Nat.pow 25 9)) q149 :); (Tropic.Lin.finish q15 q25 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 25 17)) q99
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Lin.plus _ _ _ _ _ q117 _ q150) 0 (@Tropic.checked q15 q25 _ 25 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q15 q24 (Slot.t s)) (Slot.t_pos s)) :) :);
     have q153 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q152) :); have q154 := (Tropic.Mag.strong _ _ q10 _ _ _ (Tropic.spot_intro q15 q25 9 q20 25 rfl rfl) _ _ (Tropic.spot_intro q15 q25 1 q18 25 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) (dep_eq z s)) (Tropic.Step.cmp_link _ q44 _ _ q153 q103) :); have q157 := (fun (q115 : Tropic.Cmp q15 q44 q5 q20) => have q155 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q154 _ q142) _
     (@Tropic.Mag.plus q15 q25 q10 _ q105 _ (@Tropic.Mag.plus q15 q25 q10 _ q126 _ (@Tropic.Mag.weak q15 q25 q10 q44 q5 _ (Tropic.spot_intro q15 q25 5 q5 25 rfl rfl) q20 _ (Tropic.spot_intro q15 q25 9 q20 25 rfl rfl) q115 q129
     (Tropic.Mag.twoMark q15 q10)))) :); have q156 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q15 q25 0 _ 25 rfl rfl) _ _ (Tropic.spot_intro q15 q25 1 q18 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@glitter_decay z qi1)) q85 _
     (Tropic.Mag.plus _ _ _ _ q96 _ q155) (@Tropic.checked q15 q25 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q156 :) :); have q158 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q15 q25 9 q20 25 rfl rfl) q157 :);
     have q159 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 17)) q114 (Tropic.Pack.spot (Nat.pow 25 9)) q158 :); have q165 := (Tropic.Step.prod_sign q15 q5 q16 q6 rfl true false (Classical.byContradiction q145)
     (Classical.byContradiction q163) :); have q167 := (fun (q160 : Tropic.Good q15 true false q5) => have q164 := (Tropic.Step.prod_sign q15 q5 q16 q6 rfl false false q160 (Classical.byContradiction q163) :);
     (Tropic.Step.prod_nz q15 q5 q16 q6 rfl q129 q43 (Tropic.Step.sign_zero _ _ q164 q165) :) :); (Tropic.Lin.finish q15 q25 true q5 false (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.spot_intro q15 q25 5 q5 25 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 17))
     (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Lin.plus _ _ _ _ _ q110 _ q159) 0 (@Tropic.checked q15 q25 _ 25 rfl rfl) q167 :) :); have q170 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q15 q25 12 q16 25 rfl rfl) q169 :); have q173 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) q170 (Tropic.Pack.spot (Nat.pow 25 23)) q172 :); have q174 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true D _ q108) _ q173 :); have q214 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 19)) q213 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) q170 :); have q215 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true D _ q211) _ q214 :); have q262 := (fun (q100 : Tropic.Cmp q15 q44 q5 (Slot.t s)) => have q177 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q25 5 q5 25 rfl rfl) _ _ q99 q100 q129
     (Tropic.Mag.twoMark q15 q10) :); have q198 := (fun (q175 : Tropic.Cmp q15 q44 D q22) => have q176 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q25 2 D 25 rfl rfl) _ _ (Tropic.spot_intro q15 q25 11 q22 25 rfl rfl) q175 q125
     (Tropic.Mag.twoMark q15 q10) :); have q195 := (Tropic.Mag.plus _ _ _ _ q176 _ (Tropic.Mag.plus _ _ _ _ q177 _ q194) :); have q196 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q104 _ q105) _ q195 :);
     have q197 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q15 q25 0 _ 25 rfl rfl) _ _ (Tropic.spot_intro q15 q25 1 q18 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@glitter_decay z qi1)) q85 _ (Tropic.Mag.plus _ _ _ _ q96 _ q196)
     (@Tropic.checked q15 q25 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q197 :) :); have q199 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q15 q25 11 q22 25 rfl rfl) q198 :); have q241 := (fun
     (q206 : ¬Tropic.Good q15 true false D) => have q222 := (fun (q207 : ¬Tropic.Cmp q15 q44 D q21) => have q218 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q15 q25 10 q21 25 rfl rfl) q207 :);
     have q219 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) q199 (Tropic.Pack.spot (Nat.pow 25 10)) q218 :); have q220 := (Tropic.Lin.plus _ _ _ _ _ q215 _ (Tropic.Lin.plus _ _ _ _ _ q217 _ q219) :);
     (Tropic.Lin.finish q15 q25 true D false (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q15 q25 2 D 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 18)) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 20)) (Tropic.Pack.spot
     (Nat.pow 25 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 22)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 21)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 19)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.spot
     (Nat.pow 25 10))))) q220 0 (@Tropic.checked q15 q25 _ 25 rfl rfl) q206 :) :); have q223 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q25 2 D 25 rfl rfl) _ _ (Tropic.spot_intro q15 q25 10 q21 25 rfl rfl)
     (Classical.byContradiction q222) q125 (Tropic.Mag.twoMark q15 q10) :); have q227 := (fun (q225 : Tropic.Good q15 true false q21) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q222) q125
     (Tropic.Step.sign_zero _ _ q225 q35) :); have q235 := (fun (q224 : ¬Tropic.Cmp q15 q44 q21 q17) => have q228 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q15 q25 8 q17 25 rfl rfl) q224 :);
     have q230 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q228 (Tropic.Pack.spot (Nat.pow 25 11)) q229 :); (Tropic.Lin.finish q15 q25 true q21 false (Tropic.Pack.spot (Nat.pow 25 10))
     (Tropic.spot_intro q15 q25 10 q21 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.spot
     (Nat.pow 25 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Lin.plus _ _ _ _ _ q232 _ q230) 0 q233 q227 :) :); have q236 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q222) q125 :); have q237 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q25 10 q21 25 rfl rfl) _ _ (Tropic.spot_intro q15 q25 8 q17 25 rfl rfl) (Classical.byContradiction q235) q236
     (Tropic.Mag.twoMark q15 q10) :); have q238 := (Tropic.Mag.plus _ _ _ _ q223 _ (Tropic.Mag.plus _ _ _ _ q177 _ q237) :); have q239 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q104 _ q105) _ q238 :);
     have q240 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q15 q25 0 _ 25 rfl rfl) _ _ (Tropic.spot_intro q15 q25 1 q18 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@glitter_decay z qi1)) q85 _ (Tropic.Mag.plus _ _ _ _ q96 _ q239)
     (@Tropic.checked q15 q25 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q240 :) :); have q245 := (fun (q205 : Tropic.Good q15 true true D) => have q242 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q241) q205 :);
     have q243 := (Tropic.Step.prod_right q15 q5 q3 q7 rfl (Tropic.Step.prod_left q15 D q2 q3 rfl q242) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q74 q243 :) :); have q247 := (fun
     (q106 : ¬Tropic.Cmp q15 q44 D q21) => have q200 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q15 q25 10 q21 25 rfl rfl) q106 :); have q201 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 11))) q199 (Tropic.Pack.spot (Nat.pow 25 10)) q200 :); have q204 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22))) (Tropic.Lin.ofGood _ _ _ D _ _ _ q202 q203) _ q201 :);
     (Tropic.Lin.finish q15 q25 true D true (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q15 q25 2 D 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 23)) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 22)) (Tropic.Pack.spot
     (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.spot (Nat.pow 25 23)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.spot
     (Nat.pow 25 10))))) (Tropic.Lin.plus _ _ _ _ _ q174 _ q204) 0 (@Tropic.checked q15 q25 _ 25 rfl rfl) q245 :) :); have q248 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q25 2 D 25 rfl rfl) _ _
     (Tropic.spot_intro q15 q25 10 q21 25 rfl rfl) (Classical.byContradiction q247) q125 (Tropic.Mag.twoMark q15 q10) :); have q252 := (fun (q250 : Tropic.Good q15 true false q21) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q247) q125 (Tropic.Step.sign_zero _ _ q250 q35) :); have q256 := (fun (q249 : ¬Tropic.Cmp q15 q44 q21 q17) => have q253 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q15 q25 8 q17 25 rfl rfl) q249 :); have q254 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q253 (Tropic.Pack.spot (Nat.pow 25 11)) q229 :); (Tropic.Lin.finish q15 q25 true q21 false
     (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.spot_intro q15 q25 10 q21 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11))
     (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 1))))) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Lin.plus _ _ _ _ _ q232 _ q254) 0 q233 q252 :) :);
     have q257 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q247) q125 :); have q258 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q25 10 q21 25 rfl rfl) _ _ (Tropic.spot_intro q15 q25 8 q17 25 rfl rfl)
     (Classical.byContradiction q256) q257 (Tropic.Mag.twoMark q15 q10) :); have q259 := (Tropic.Mag.plus _ _ _ _ q248 _ (Tropic.Mag.plus _ _ _ _ q177 _ q258) :); have q260 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q104 _ q105) _ q259 :); have q261 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q15 q25 0 _ 25 rfl rfl) _ _ (Tropic.spot_intro q15 q25 1 q18 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@glitter_decay z qi1)) q85 _ (Tropic.Mag.plus _ _ _ _ q96 _ q260) (@Tropic.checked q15 q25 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q261 :) :); have q263 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q99 q262 :); have q267 := (fun
     (q97 : ¬Tropic.Cmp q15 q44 q5 q20) => have q264 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q15 q25 9 q20 25 rfl rfl) q97 :); have q265 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 17)) q263
     (Tropic.Pack.spot (Nat.pow 25 9)) q264 :); (Tropic.Lin.finish q15 q25 false q5 false (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.spot_intro q15 q25 5 q5 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 17)) (Tropic.Pack.spot (Nat.pow 25 9))))
     (Tropic.Lin.plus _ _ _ _ _ q98 _ q265) 0 (@Tropic.checked q15 q25 _ 25 rfl rfl) q129 :) :); have q268 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q267) q129 :); have q269 := (Tropic.Mag.strong _ _ q10 _ _ _
     (Tropic.spot_intro q15 q25 9 q20 25 rfl rfl) _ _ (Tropic.spot_intro q15 q25 1 q18 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (dep_eq z s)) q268 :); have q274 := (fun (q271 : Tropic.Cmp q15 q44 D q22) =>
     have q272 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q269 _ q105) _ (@Tropic.Mag.plus q15 q25 q10 _ (@Tropic.Mag.weak q15 q25 q10 q44 D _ (Tropic.spot_intro q15 q25 2 D 25 rfl rfl) q22 _
     (Tropic.spot_intro q15 q25 11 q22 25 rfl rfl) q271 q125 (Tropic.Mag.twoMark q15 q10)) _ (@Tropic.Mag.plus q15 q25 q10 _ (@Tropic.Mag.weak q15 q25 q10 q44 q5 _ (Tropic.spot_intro q15 q25 5 q5 25 rfl rfl) q20 _
     (Tropic.spot_intro q15 q25 9 q20 25 rfl rfl) (Classical.byContradiction q267) q129 (Tropic.Mag.twoMark q15 q10)) _ q194)) :); have q273 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q15 q25 0 _ 25 rfl rfl) _ _
     (Tropic.spot_intro q15 q25 1 q18 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@glitter_decay z qi1)) q85 _ (Tropic.Mag.plus _ _ _ _ q96 _ q272) (@Tropic.checked q15 q25 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q273 :) :);
     have q275 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q15 q25 11 q22 25 rfl rfl) q274 :); have q288 := (fun (q270 : ¬Tropic.Cmp q15 q44 D q21) => have q276 := (Tropic.Lin.ofSmall _ _ true _ false _ _
     (Tropic.spot_intro q15 q25 10 q21 25 rfl rfl) q270 :); have q277 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) q275 (Tropic.Pack.spot (Nat.pow 25 10)) q276 :); have q278 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22))) (Tropic.Lin.ofGood _ _ _ D _ _ _ q202 q203) _ q277 :); have q282 := (fun (q280 : ¬Tropic.Good q15 true false D) => Tropic.Lin.finish q15 q25 true D false (Tropic.Pack.spot
     (Nat.pow 25 2)) (Tropic.spot_intro q15 q25 2 D 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 18)) (Tropic.Pack.spot
     (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 20)) (Tropic.Pack.spot (Nat.pow 25 18))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 21)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 22)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10))
     (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.spot (Nat.pow 25 10)))))
     (@Tropic.Lin.plus q15 q25 _ D _ q215 _ (@Tropic.Lin.plus q15 q25 _ D _ q217 _ q277)) 0 (@Tropic.checked q15 q25 _ 25 rfl rfl) q280 :); have q286 := (fun (q279 : Tropic.Good q15 true true D) => have q283 := (Tropic.Step.sign_zero _ _
     (Classical.byContradiction q282) q279 :); have q284 := (Tropic.Step.prod_right q15 q5 q3 q7 rfl (Tropic.Step.prod_left q15 D q2 q3 rfl q283) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q74 q284 :) :);
     (Tropic.Lin.finish q15 q25 true D true (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q15 q25 2 D 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 23)) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 22)) (Tropic.Pack.spot
     (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.spot (Nat.pow 25 23)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.spot
     (Nat.pow 25 10))))) (Tropic.Lin.plus _ _ _ _ _ q174 _ q278) 0 (@Tropic.checked q15 q25 _ 25 rfl rfl) q286 :) :); have q289 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q25 2 D 25 rfl rfl) _ _
     (Tropic.spot_intro q15 q25 10 q21 25 rfl rfl) (Classical.byContradiction q288) q125 (Tropic.Mag.twoMark q15 q10) :); have q290 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q25 5 q5 25 rfl rfl) _ _
     (Tropic.spot_intro q15 q25 9 q20 25 rfl rfl) (Classical.byContradiction q267) q129 (Tropic.Mag.twoMark q15 q10) :); have q294 := (fun (q292 : Tropic.Good q15 true false q21) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q288) q125 (Tropic.Step.sign_zero _ _ q292 q35) :); have q298 := (fun (q291 : ¬Tropic.Cmp q15 q44 q21 q17) => have q295 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q15 q25 8 q17 25 rfl rfl) q291 :); have q296 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q295 (Tropic.Pack.spot (Nat.pow 25 11)) q229 :); (Tropic.Lin.finish q15 q25 true q21 false
     (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.spot_intro q15 q25 10 q21 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11))
     (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 1))))) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Lin.plus _ _ _ _ _ q232 _ q296) 0 q233 q294 :) :);
     have q299 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q288) q125 :); have q300 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q25 10 q21 25 rfl rfl) _ _ (Tropic.spot_intro q15 q25 8 q17 25 rfl rfl)
     (Classical.byContradiction q298) q299 (Tropic.Mag.twoMark q15 q10) :); have q301 := (Tropic.Mag.plus _ _ _ _ q289 _ (Tropic.Mag.plus _ _ _ _ q290 _ q300) :); have q302 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q269 _ q105) _ q301 :); have q306 := (Tropic.Mag.forceOut _ _ _ _ _ _ q303 _ _ (Tropic.spot_intro q15 q25 1 q18 25 rfl rfl) q304 q85 _ (Tropic.Mag.plus _ _ _ _ q96 _ q302) q305 :);
     (Tropic.Mag.finish _ _ q306 :)
   exact Eq.mpr (id q11) (Classical.byContradiction q307))

def amp := s.a⁻¹ - s.b⁻¹
def trouble := hlog (2 / s.ell)

lemma amp_mod (hs : s.Mod Ceiling) :
    Ceiling.Mod (amp s) ∧ Ceiling.Mod (amp s / s.ell) ∧ Ceiling.Mod (amp s * trouble s) := by
  have nu := s.nu_bounds
  have cost := s.self_bounds
  rw [Slot.self] at cost
  rw [Slot.nu] at nu cost
  unfold amp trouble
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := (Slot.a s)⁻¹
   let q3 := (Slot.b s)⁻¹
   let q4 := q2 - q3
   let q5 := q4 / Slot.ell s
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q7 := hlog (2 / Slot.ell s)
   let q8 := q4 * q7
   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q10 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
   let q11 := HB.a (Slot.I s)
   let q12 := Tropic.Op.sub q10 (HB.b (Slot.I s)) q11
   let q13 := Slot.mu s / Slot.b s
   let q14 := Slot.t s * q4
   let q15 := Tropic.Op.sub q10 q13 q14
   let q16 := Slot.t s * q14
   let q17 := q16 * hlog (2 / Slot.ell s)
   let q18 := Slot.t s * 2
   let q19 := Tropic.Step.one q10
   let q20 := HB.ell (Slot.I s)
   let q21 := Tropic.Op.inv q10 q20
   let q22 := Slot.t s * Slot.ell s
   let q23 : (Tropic.Basis q10) := { base := 27, env := Tropic.fork q10 13 (Tropic.fork q10 6 (Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q12) (Tropic.fork q10 1 (fun h => q11) fun h => HB.b (Slot.I s))) (Tropic.fork q10 4
                                       (Tropic.fork q10 3 (fun h => 2 * Slot.a s) fun h => Tropic.Op.sub q10 (HB.b (Slot.I s)) (2 * Slot.a s)) (Tropic.fork q10 5 (fun h => q15) fun h => q14))) (Tropic.fork q10 9 (Tropic.fork q10 7 (fun h =>
                                       q13) (Tropic.fork q10 8 (fun h => q16 / 2) fun h => q16)) (Tropic.fork q10 11 (Tropic.fork q10 10 (fun h => Tropic.Op.sub q10 (q16 / 2) q17) fun h => q17) (Tropic.fork q10 12 (fun h =>
                                       Tropic.Op.sub q10 q17 (Slot.t s * (q18 / Slot.a s))) fun h => Slot.t s * (q18 / Slot.a s))))) (Tropic.fork q10 20 (Tropic.fork q10 16 (Tropic.fork q10 14 (fun h => q19) (Tropic.fork q10 15 (fun h =>
     q8) fun h => q4)) (Tropic.fork q10 18 (Tropic.fork q10 17 (fun h => q7) fun h => q2) (Tropic.fork q10 19 (fun h => Slot.t s) fun h => q18))) (Tropic.fork q10 24 (Tropic.fork q10 22 (Tropic.fork q10 21 (fun h => q18 / Slot.a s) fun h =>
     q3) (Tropic.fork q10 23 (fun h => q5) fun h => q20)) (Tropic.fork q10 26 (Tropic.fork q10 25 (fun h => q21) fun h => q22) (Tropic.fork q10 27 (fun h => Tropic.Op.sub q10 q14 (Slot.mu s / Slot.a s)) fun h => Slot.mu s / Slot.a s)))) }
   have q24 := Tropic.spot_intro q10 q23 2 (HB.b (Slot.I s)) 27 rfl rfl
   have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q23 0 q12 27 rfl rfl) _ _ (Tropic.spot_intro q10 q23 1 q11 27 rfl rfl) _ _ q24 (Tropic.Op.subRow q10 (HB.b (Slot.I s)) q11)
   have q26 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) 2
   have q27 := Tropic.spot_intro q10 q23 3 (2 * Slot.a s) 27 rfl rfl
   have q28 := Tropic.Op.scaleMul q10 2 q11 (2 * Slot.a s) 1 2 rfl (Tropic.Op.castRow q10 2)
   have q29 := Tropic.Lin.rscale _ _ _ _ q27 _ _ (Tropic.spot_intro q10 q23 1 q11 27 rfl rfl) _ _ q28
   have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q29) _ (@Tropic.Lin.radd q10 q23 _ _ (@Tropic.spot_intro q10 q23 4 _ 27 rfl rfl) _ _ q27 _ _ q24 (@Tropic.Op.subRow q10 _ _))
   have q31 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q30)
   let q34 := Tropic.Step.two q10
   let q36 := Scale.v Ceiling
   have q38 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
   have q39 := @Iff.mp _ (¬Tropic.Cmp q10 (Ej 0) (Ej 50) q19) (@Iff.refl _) q38
   have q40 := Tropic.Step.cmp_link q10 (Scale.v (EjS 50)) (Ej 50) q19 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q39)
   let q42 := Tropic.Step.zero q10
   have q44 := fun (q41 : Tropic.Good q10 false false q2) => @Iff.mp (0 < q11) (¬Tropic.Good q10 true true q11) (Tropic.Op.ltNot q10 q42 q11) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q10 q11 q2 rfl _ _)
     (@Tropic.Step.of_zero q10 q2 _ q41))
   have q45 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q23 18 q2 27 rfl rfl) _ _ (Tropic.spot_intro q10 q23 14 q19 27 rfl rfl) (And.left (@And.right _ _ hs)) q44 (Tropic.Mag.rootMark q10 q36)
   have q47 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzNeg q10 q23 _ (@Tropic.Lin.radd q10 q23 q4 _ (Tropic.spot_intro q10 q23 16 q4 27 rfl rfl) q3 _ (@Tropic.spot_intro q10 q23 22 q3 27 rfl rfl) q2 _
     (Tropic.spot_intro q10 q23 18 q2 27 rfl rfl) (@Tropic.Op.subRow q10 q2 q3)))
   have q57 := @Iff.mp _ (Tropic.Good q10 true true q15) (Tropic.Op.leSub q10 q13 q14) (@And.left _ _ nu)
   have q58 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q10 q23 5 q15 27 rfl rfl) q57
   have q64 := fun (q62 : Tropic.Good q10 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q10 true true (Slot.t s)) (Tropic.Op.ltNot q10 q42 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q10 (Slot.t s) true q62)
   have q69 := fun (q65 : Tropic.Good q10 false false q20) => have q66 := (Iff.mpr (Tropic.Step.inv_good q10 q20 q21 rfl false false) q65 :); have q67 := (Iff.mp (Tropic.Step.inv_good q10 q20 q21 rfl true true)
     (Tropic.Step.of_zero _ _ true q66) :); (@Iff.mp (0 < q20) (¬Tropic.Good q10 true true q20) (Tropic.Op.ltNot q10 q42 q20) (HB.ell_pos (Slot.I s)) q67 :)
   have q70 := Tropic.Step.prod_nz q10 (Slot.t s) q20 q22 rfl q64 q69
   have q75 := fun (q72 : Tropic.Good q10 false false q12) => have q73 := (@Iff.mpr _ (Tropic.Good q10 true true q12) (Tropic.Op.leSub q10 (HB.b (Slot.I s)) q11) (Tropic.Step.of_zero _ _ true q72) :);
     (Iff.mp (Tropic.Op.ltNot q10 q11 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) q73 :)
   have q80 := fun (q78 : ¬Tropic.Good q10 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q10 true true (Slot.t s)) (Tropic.Op.ltNot q10 q42 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q78)
   have q83 := fun (q81 : ¬Tropic.Good q10 true false q21) => @Iff.mp (0 < q20) (¬Tropic.Good q10 true true q20) (Tropic.Op.ltNot q10 q42 q20) (HB.ell_pos (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good q10 q20 q21 rfl true true)
     (@Tropic.Step.sign_cover q10 q21 q81))
   have q84 := Iff.mp (Tropic.Step.inv_good q10 q20 q21 rfl true false) (Classical.byContradiction q83)
   have q85 := Tropic.Step.prod_sign q10 (Slot.t s) q20 q22 rfl false false (Classical.byContradiction q80) q84
   have q107 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro q10 q23 8 _ 27 rfl rfl) _ _ (Tropic.spot_intro q10 q23 9 q16 27 rfl rfl) _ _ (@Tropic.Op.scaleMul q10 _ q16 _ 2 1 (@Tropic.Op.flipMul q10 q16 _ _ (@Tropic.Op.divRow q10 q16 _))
     (@Tropic.Op.scaleInv q10 _ 0 1 (Tropic.Op.castRow q10 2)))
   have q108 := Tropic.Lin.rzPlus _ _ _ q107 _ (@Tropic.Lin.rzTimes q10 q23 _ (@Tropic.Lin.radd q10 q23 _ _ (@Tropic.spot_intro q10 q23 10 _ 27 rfl rfl) q17 _ (@Tropic.spot_intro q10 q23 11 q17 27 rfl rfl) _ _
     (@Tropic.spot_intro q10 q23 8 _ 27 rfl rfl) (@Tropic.Op.subRow q10 _ q17)) 2)
   have q111 := Tropic.spot_intro q10 q23 10 (Tropic.Op.sub q10 (q16 / 2) q17) 27 rfl rfl
   have q112 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 (q16 / 2) q17)) (@Tropic.Op.leSub q10 _ q17) (@And.left _ _ cost)
   have q113 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q111 q112) 2
   have q136 := Tropic.spot_intro q10 q23 21 (q18 / Slot.a s) 27 rfl rfl
   have q138 := Tropic.spot_intro q10 q23 19 (Slot.t s) 27 rfl rfl
   have q139 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul q10 (Slot.t s) 2 q18 rfl) (Tropic.Op.castRow q10 2)
   have q140 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q10 q23 20 q18 27 rfl rfl) _ _ q138 _ _ q139
   have q144 := fun (q137 : ¬Tropic.Promo q10 true (Slot.t s) q18) => have q141 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q23 20 q18 27 rfl rfl) q137 :); have q142 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true
     (Slot.t s) _ q140) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20))) q141 :); (Tropic.Lin.finish q10 q23 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 27 19)) q138 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                                          (Tropic.Pack.spot (Nat.pow 27 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 19)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                          (Nat.pow 27 20)))) q142 1 (@Tropic.checked q10 q23 _ 27 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q10 q42 (Slot.t s)) (Slot.t_pos s)) :)
   have q145 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q144)
   have q146 := Tropic.Step.prod_nz q10 q18 q2 (q18 / Slot.a s) (Tropic.Op.divRow q10 q18 q11) (Tropic.Step.cmp_link _ q34 _ _ q145 q64) q44
   have q147 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q23 20 q18 27 rfl rfl) _ _ (Tropic.spot_intro q10 q23 18 q2 27 rfl rfl) _ _ q136 (Tropic.Op.divRow q10 q18 q11) q146
   have q148 := Tropic.Mag.ofUnit _ _ q36 _ q147
   have q151 := Tropic.spot_intro q10 q23 12 (Tropic.Op.sub q10 q17 (Slot.t s * (q18 / Slot.a s))) 27 rfl rfl
   have q152 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q17 (Slot.t s * (q18 / Slot.a s)))) (@Tropic.Op.leSub q10 q17 _) (@And.right _ _ cost)
   have q160 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q144)
   have q163 := Tropic.checked q10 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 27 19)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20))) 1))) 27 rfl rfl
   have q165 := fun (q159 : ¬Tropic.Cmp q10 q34 q18 (Slot.t s)) => have q161 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q138 q159) 2 :);
     have q162 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q23 _ q18 _ (@Tropic.Lin.rzNeg q10 q23 _ q140)) _ q161 :);
     (Tropic.Lin.finish q10 q23 true q18 true (Tropic.Pack.spot (Nat.pow 27 20)) (Tropic.spot_intro q10 q23 20 q18 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 20)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 19)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19))) 2)) q162 0 q163 q160 :)
   have q166 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q23 20 q18 27 rfl rfl) _ _ q138 (Classical.byContradiction q165) (Tropic.Step.cmp_link _ q34 _ _ q145 q64) (Tropic.Mag.twoMark q10 q36)
   have q174 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q10 q23 24 q20 27 rfl rfl) _ _ (Tropic.spot_intro q10 q23 25 q21 27 rfl rfl) rfl q69
   have q175 := Tropic.Mag.ofUnit _ _ q36 _ (Tropic.Mag.negUnit _ _ _ q174)
   have q178 := fun (q176 : Tropic.Good q10 false false q21) => @Iff.mp (0 < q20) (¬Tropic.Good q10 true true q20) (Tropic.Op.ltNot q10 q42 q20) (HB.ell_pos (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good q10 q20 q21 rfl true true)
     (@Tropic.Step.of_zero q10 q21 _ q176))
   have q182 := Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.ofUnit q10 q23 q36 _ (@Tropic.Mag.ofMul q10 q23 _ _ q138 q20 _ (Tropic.spot_intro q10 q23 24 q20 27 rfl rfl) q22 _ (@Tropic.spot_intro q10 q23 26 q22 27 rfl rfl) rfl q70))
   have q184 := Tropic.spot_intro q10 q23 28 (Slot.mu s / Slot.a s) 27 rfl rfl
   have q185 := Tropic.Step.prod_nz q10 q22 q2 (Slot.mu s / Slot.a s) (Tropic.Op.divRow q10 q22 q11) q70 q44
   have q186 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q23 26 q22 27 rfl rfl) _ _ (Tropic.spot_intro q10 q23 18 q2 27 rfl rfl) _ _ q184 (Tropic.Op.divRow q10 q22 q11) q185
   have q187 := Tropic.Mag.ofUnit _ _ q36 _ q186
   have q189 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q10 q23 _ (@Tropic.Lin.radd q10 q23 q15 _ (Tropic.spot_intro q10 q23 5 q15 27 rfl rfl) q14 _ (Tropic.spot_intro q10 q23 6 q14 27 rfl rfl) q13 _
     (Tropic.spot_intro q10 q23 7 q13 27 rfl rfl) (@Tropic.Op.subRow q10 q13 q14)))
   have q195 := fun (q191 : Tropic.Good q10 false false q11) => have q192 := (Iff.mpr (Tropic.Step.inv_good q10 q11 q2 rfl false false) q191 :); have q193 := (Iff.mp (Tropic.Step.inv_good q10 q11 q2 rfl true true)
     (Tropic.Step.of_zero q10 q2 true q192) :); (@Iff.mp (0 < q11) (¬Tropic.Good q10 true true q11) (Tropic.Op.ltNot q10 q42 q11) (HB.a_pos (Slot.I s)) q193 :)
   have q196 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q10 q23 1 q11 27 rfl rfl) _ _ (Tropic.spot_intro q10 q23 18 q2 27 rfl rfl) rfl q195
   have q200 := Tropic.Mag.ofUnit _ _ q36 _ q196
   have q213 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzPlus q10 q23 _ (@Tropic.Lin.radd q10 q23 q15 _ (Tropic.spot_intro q10 q23 5 q15 27 rfl rfl) q14 _ (Tropic.spot_intro q10 q23 6 q14 27 rfl rfl) q13 _
     (Tropic.spot_intro q10 q23 7 q13 27 rfl rfl) (@Tropic.Op.subRow q10 q13 q14)) _ (@Tropic.Lin.radd q10 q23 _ _ (@Tropic.spot_intro q10 q23 27 _ 27 rfl rfl) _ _ q184 q14 _ (Tropic.spot_intro q10 q23 6 q14 27 rfl rfl)
     (@Tropic.Op.subRow q10 q14 _)))
   have q216 := Tropic.spot_intro q10 q23 27 (Tropic.Op.sub q10 q14 (Slot.mu s / Slot.a s)) 27 rfl rfl
   have q217 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q14 (Slot.mu s / Slot.a s))) (Tropic.Op.leSub q10 q14 (Slot.mu s / Slot.a s)) (@And.right _ _ nu)
   have q230 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.rzNeg q10 q23 _ (@Tropic.Lin.radd q10 q23 q4 _ (Tropic.spot_intro q10 q23 16 q4 27 rfl rfl) q3 _ (Tropic.spot_intro q10 q23 22 q3 27 rfl rfl) q2 _
     (Tropic.spot_intro q10 q23 18 q2 27 rfl rfl) (@Tropic.Op.subRow q10 q2 q3)))
   have q244 := Tropic.spot_intro q10 q23 4 (Tropic.Op.sub q10 (HB.b (Slot.I s)) (2 * Slot.a s)) 27 rfl rfl
   have q245 := Tropic.Op.leSub q10 (HB.b (Slot.I s)) (2 * Slot.a s)
   have q246 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 (HB.b (Slot.I s)) (2 * Slot.a s))) q245 (Params.b_le s)
   have q250 := fun (q248 : Tropic.Good q10 true true q12) => Iff.mp (Tropic.Op.ltNot q10 q11 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (Tropic.Op.leSub q10 (HB.b (Slot.I s)) q11) q248)
   have q252 := fun (q1 : ¬(Scale.Mod Ceiling q4 ∧ Scale.Mod Ceiling q5 ∧ Scale.Mod Ceiling q8)) => have q243 := (fun (q32 : Tropic.Promo q10 true q12 (HB.b (Slot.I s))) => have q51 := (fun (q49 : ¬Tropic.Good q10 true false q3) =>
     Tropic.Step.promo_sign _ _ _ _ q32 (@Iff.mp _ _ (@Tropic.Step.inv_good q10 _ q3 rfl _ _) (@Tropic.Step.sign_cover q10 q3 q49)) :); have q52 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q10 q23 22 q3 27 rfl rfl)
     (Classical.byContradiction q51) :); have q77 := (fun (q71 : Tropic.Good q10 false false q3) => Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q32) q75 (@Iff.mp _ _ (@Tropic.Step.inv_good q10 _ q3 rfl _ _) q71) :);
     have q86 := (Tropic.Step.prod_sign q10 q22 q3 q13 (Tropic.Op.divRow q10 q22 (HB.b (Slot.I s))) false false q85 (Classical.byContradiction q51) :); have q88 := (fun (q61 : Tropic.Good q10 true true q13) =>
     Tropic.Step.prod_nz q10 q22 q3 q13 (Tropic.Op.divRow q10 q22 (HB.b (Slot.I s))) q70 q77 (Tropic.Step.sign_zero _ _ q86 q61) :); have q90 := (fun (q55 : ¬Tropic.Promo q10 true q13 q14) => have q56 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q10 q23 6 q14 27 rfl rfl) q55 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q58 :);
     have q60 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q23 _ q13 _ (@Tropic.Lin.radd q10 q23 q15 _ (@Tropic.spot_intro q10 q23 5 q15 27 rfl rfl) q14 _ (@Tropic.spot_intro q10 q23 6 q14 27 rfl rfl) q13 _
     (Tropic.spot_intro q10 q23 7 q13 27 rfl rfl) (@Tropic.Op.subRow q10 q13 q14))) _ q59 :); (Tropic.Lin.finish q10 q23 true q13 true (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.spot_intro q10 q23 7 q13 27 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) q60 0 (@Tropic.checked q10 q23 _ 27 rfl rfl) q88 :) :); have q93 := (fun (q54 : Tropic.Good q10 true true q4) => have q91 := (Tropic.Step.prod_sign q10
     (Slot.t s) q4 q14 rfl false true (Classical.byContradiction q80) q54 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q90) q91 :) :); have q95 := (fun (q46 : ¬Tropic.Cmp q10 q34 q4 q2) =>
     have q48 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q23 18 q2 27 rfl rfl) q46 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))) q48 (Tropic.Pack.spot
     (Nat.pow 27 22)) q52 :); (Tropic.Lin.finish q10 q23 true q4 true (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.spot_intro q10 q23 16 q4 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 16)) (Tropic.Pack.spot (Nat.pow 27 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))) (Tropic.Pack.spot (Nat.pow 27 22))))
     (Tropic.Lin.plus _ _ _ _ _ q47 _ q53) 0 (@Tropic.checked q10 q23 _ 27 rfl rfl) q93 :) :); have q97 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q90) :); have q98 := (Tropic.Step.prod_nz q10 q22 q3 q13
     (Tropic.Op.divRow q10 q22 (HB.b (Slot.I s))) q70 q77 :); have q100 := (fun (q96 : Tropic.Good q10 false false q4) => have q99 := (Tropic.Step.prod_right q10 (Slot.t s) q4 q14 rfl q96 :);
     (Tropic.Step.cmp_link _ q34 _ _ q97 q98 q99 :) :); have q101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q23 16 q4 27 rfl rfl) _ _ (Tropic.spot_intro q10 q23 18 q2 27 rfl rfl) (Classical.byContradiction q95) q100
     (Tropic.Mag.twoMark q10 q36) :); have q103 := (fun (q37 : ¬Tropic.Cmp q10 q36 q4 q19) => have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q23 14 q19 27 rfl rfl) _ _
     (Tropic.spot_intro q10 q23 16 q4 27 rfl rfl) q37 q40 _ (Tropic.Mag.plus _ _ _ _ q45 _ q101) (@Tropic.checked q10 q23 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q102 :) :); have q119 := (fun (q116 : ¬Tropic.Good q10 true false q4) =>
     have q117 := (Tropic.Step.prod_sign q10 (Slot.t s) q4 q14 rfl false true (Classical.byContradiction q80) (Tropic.Step.sign_cover _ _ q116) :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q90) q117 :) :);
     have q120 := (Tropic.Step.prod_sign q10 (Slot.t s) q4 q14 rfl false false (Classical.byContradiction q80) (Classical.byContradiction q119) :); have q121 := (Tropic.Step.prod_sign q10 (Slot.t s) q14 q16 rfl false false
     (Classical.byContradiction q80) q120 :); have q123 := (fun (q115 : Tropic.Good q10 true true q16) => Tropic.Step.prod_nz q10 (Slot.t s) q14 q16 rfl q64 (Tropic.Step.cmp_link _ q34 _ _ q97 q98) (Tropic.Step.sign_zero _ _ q121 q115) :);
     have q125 := (fun (q106 : ¬Tropic.Promo q10 true q16 q17) => have q109 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q23 11 q17 27 rfl rfl) q106 :); have q110 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 11))) q109 2 :); have q114 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q108) _ (Tropic.Lin.plus _ _ _ _ _ q110 _ q113) :); (Tropic.Lin.finish q10 q23 true q16 true (Tropic.Pack.spot
     (Nat.pow 27 9)) (Tropic.spot_intro q10 q23 9 q16 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 8)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 27 9)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) 2)) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) 2))) q114 0 (@Tropic.checked q10 q23 _ 27 rfl rfl) q123 :) :);
     have q126 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q125) :); have q127 := (Tropic.Step.prod_nz q10 (Slot.t s) q14 q16 rfl q64 (Tropic.Step.cmp_link _ q34 _ _ q97 q98) :); have q129 := (fun
     (q105 : Tropic.Good q10 false false q7) => Tropic.Step.cmp_link _ q34 _ _ q126 q127 (Tropic.Step.prod_right q10 q16 q7 q17 rfl q105) :); have q130 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q23 16 q4 27 rfl rfl) _ _
     (Tropic.spot_intro q10 q23 17 q7 27 rfl rfl) _ _ (Tropic.spot_intro q10 q23 15 q8 27 rfl rfl) rfl (Tropic.Step.prod_nz q10 q4 q7 q8 rfl q100 q129) :); have q131 := (Tropic.Mag.ofUnit _ _ q36 _ q130 :);
     have q132 := (Tropic.Mag.ofUnit _ _ q36 _ (@Tropic.Mag.negUnit q10 q23 _ (@Tropic.Mag.ofMul q10 q23 _ _ (@Tropic.spot_intro q10 q23 19 _ 27 rfl rfl) q4 _ (Tropic.spot_intro q10 q23 16 q4 27 rfl rfl) q14 _
     (Tropic.spot_intro q10 q23 6 q14 27 rfl rfl) rfl (Tropic.Step.cmp_link _ q34 _ _ q97 q98))) :); have q133 := (Tropic.Mag.ofUnit _ _ q36 _ (@Tropic.Mag.negUnit q10 q23 _ (@Tropic.Mag.ofMul q10 q23 _ _
     (@Tropic.spot_intro q10 q23 19 _ 27 rfl rfl) q14 _ (Tropic.spot_intro q10 q23 6 q14 27 rfl rfl) q16 _ (Tropic.spot_intro q10 q23 9 q16 27 rfl rfl) rfl q127)) :); have q134 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q131 _ q45) _ (Tropic.Mag.plus _ _ _ _ q132 _ q133) :); have q135 := (Tropic.Mag.ofUnit _ _ q36 _ (@Tropic.Mag.negUnit q10 q23 _ (@Tropic.Mag.ofMul q10 q23 q16 _
     (Tropic.spot_intro q10 q23 9 q16 27 rfl rfl) q7 _ (Tropic.spot_intro q10 q23 17 q7 27 rfl rfl) q17 _ (Tropic.spot_intro q10 q23 11 q17 27 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q34 q16 q17 q126 q127))) :);
     have q155 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q125) :); have q157 := (fun (q149 : ¬Tropic.Cmp q10 q34 q17 (Slot.t s * (q18 / Slot.a s))) => have q150 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (@Tropic.spot_intro q10 q23 13 _ 27 rfl rfl) q149 :); have q153 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) q150 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))
     (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q151 q152) :); have q154 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q23 _ q17 _ (@Tropic.Lin.radd q10 q23 _ _ (@Tropic.spot_intro q10 q23 12 _ 27 rfl rfl) _ _
     (@Tropic.spot_intro q10 q23 13 _ 27 rfl rfl) q17 _ (Tropic.spot_intro q10 q23 11 q17 27 rfl rfl) (@Tropic.Op.subRow q10 q17 _))) _ q153 :); (Tropic.Lin.finish q10 q23 true q17 true (Tropic.Pack.spot (Nat.pow 27 11))
     (Tropic.spot_intro q10 q23 11 q17 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))) q154 0 (@Tropic.checked q10 q23 _ 27 rfl rfl) q155 :) :); have q158 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q23 11 q17 27 rfl rfl) _ _ (@Tropic.spot_intro q10 q23 13 _ 27 rfl rfl) (Classical.byContradiction q157) (Tropic.Step.cmp_link _ q34 _ _ q126 q127) (Tropic.Mag.twoMark q10 q36) :);
     have q167 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q23 q36 _ (@Tropic.Mag.ofMul q10 q23 _ _ q138 _ _ q136 _ _ (@Tropic.spot_intro q10 q23 13 _ 27 rfl rfl) rfl (@Tropic.Step.prod_nz q10 _ _ _ rfl q64 q146))) _
     (Tropic.Mag.plus _ _ _ _ q158 _ q166) :); have q168 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q135 _ q148) _ q167 :); have q170 := (fun (q104 : ¬Tropic.Cmp q10 q36 q8 q19) => have q169 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q23 14 q19 27 rfl rfl) _ _ (Tropic.spot_intro q10 q23 15 q8 27 rfl rfl) q104 q40 _ (Tropic.Mag.plus _ _ _ _ q134 _ q168) (@Tropic.checked q10 q23 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q169 :) :);
     have q173 := (fun (q35 : Tropic.Cmp q10 q36 q5 q19) => have q171 := (@And.intro (Scale.Mod Ceiling q5) (Scale.Mod Ceiling q8) q35 (Classical.byContradiction q170) :); have q172 := (@And.intro (Scale.Mod Ceiling q4) _
     (Classical.byContradiction q103) q171 :); (q1 q172 :) :); have q179 := (Tropic.Step.prod_nz q10 q4 q21 q5 (Tropic.Op.divRow q10 q4 q20) q100 q178 :); have q180 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q10 q23 16 q4 27 rfl rfl) _ _ (Tropic.spot_intro q10 q23 25 q21 27 rfl rfl) _ _ (Tropic.spot_intro q10 q23 23 q5 27 rfl rfl) (Tropic.Op.divRow q10 q4 q20) q179 :); have q181 := (Tropic.Mag.ofUnit _ _ q36 _ q180 :);
     have q183 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q175 _ q181) _ q182 :); have q197 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q32) q75 :); have q198 := (Tropic.Mag.ofInv _ _ _ _ q24 _ _
     (Tropic.spot_intro q10 q23 22 q3 27 rfl rfl) rfl q197 :); have q199 := (Tropic.Mag.ofUnit _ _ q36 _ (Tropic.Mag.negUnit _ _ _ q198) :); have q201 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q200 _ q199) _
     (@Tropic.Mag.plus q10 q23 q36 _ q175 _ (@Tropic.Mag.plus q10 q23 q36 _ q181 _ q45)) :); have q208 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q90) :); have q214 := (Tropic.Lin.ofGood _ _ _ q15 false _ _
     (Tropic.spot_intro q10 q23 7 q13 27 rfl rfl) q86 :); have q215 := (Tropic.Lin.plus _ _ _ _ _ q213 (Tropic.Pack.spot (Nat.pow 27 7)) q214 :); have q228 := (fun (q33 : Tropic.Cmp q10 q34 q11 (HB.b (Slot.I s))) => have q204 := (fun
     (q190 : Tropic.Cmp q10 q34 q14 q13) => have q202 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q23 q36 _ (@Tropic.Mag.ofUnit q10 q23 q36 _ (@Tropic.Mag.ofMul q10 q23 _ _ q138 q20 _
     (Tropic.spot_intro q10 q23 24 q20 27 rfl rfl) q22 _ (Tropic.spot_intro q10 q23 26 q22 27 rfl rfl) rfl q70)) _ (@Tropic.Mag.ofUnit q10 q23 q36 _ (@Tropic.Mag.ofMul q10 q23 q22 _ (Tropic.spot_intro q10 q23 26 q22 27 rfl rfl) q3 _
     (Tropic.spot_intro q10 q23 22 q3 27 rfl rfl) q13 _ (Tropic.spot_intro q10 q23 7 q13 27 rfl rfl) (Tropic.Op.divRow q10 q22 (HB.b (Slot.I s))) q98))) _ (@Tropic.Mag.plus q10 q23 q36 _ q132 _ (@Tropic.Mag.plus q10 q23 q36 _
     (@Tropic.Mag.weak q10 q23 q36 q34 q11 _ (Tropic.spot_intro q10 q23 1 q11 27 rfl rfl) _ _ q24 q33 q195 (Tropic.Mag.twoMark q10 q36)) _ (@Tropic.Mag.weak q10 q23 q36 q34 q14 _ (Tropic.spot_intro q10 q23 6 q14 27 rfl rfl) q13 _
     (Tropic.spot_intro q10 q23 7 q13 27 rfl rfl) q190 (Tropic.Step.cmp_link _ q34 _ _ q97 q98) (Tropic.Mag.twoMark q10 q36)))) :); have q203 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q23 14 q19 27 rfl rfl) _ _
     (Tropic.spot_intro q10 q23 23 q5 27 rfl rfl) q173 q40 _ (Tropic.Mag.plus _ _ _ _ q201 _ q202) (@Tropic.checked q10 q23 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q203 :) :); have q205 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q10 q23 7 q13 27 rfl rfl) q204 :); have q210 := (fun (q188 : ¬Tropic.Cmp q10 q34 q14 q15) => have q206 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q10 q23 5 q15 27 rfl rfl) q188 :);
     have q207 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q205 (Tropic.Pack.spot (Nat.pow 27 5)) q206 :); (Tropic.Lin.finish q10 q23 true q14 true (Tropic.Pack.spot (Nat.pow 27 6))
     (Tropic.spot_intro q10 q23 6 q14 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Lin.plus _ _ _ _ _ q189 _ q207) 0 (@Tropic.checked q10 q23 _ 27 rfl rfl) q208 :) :);
     have q211 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q23 6 q14 27 rfl rfl) _ _ (Tropic.spot_intro q10 q23 5 q15 27 rfl rfl) (Classical.byContradiction q210) (Tropic.Step.cmp_link _ q34 _ _ q97 q98)
     (Tropic.Mag.twoMark q10 q36) :); have q221 := (fun (q219 : Tropic.Good q10 true false q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q210) (Tropic.Step.cmp_link _ q34 _ _ q97 q98)
     (Tropic.Step.sign_zero _ _ q219 q57) :); have q223 := (fun (q212 : ¬Tropic.Cmp q10 q34 q15 (Slot.mu s / Slot.a s)) => have q218 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 28)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q184 q212) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q216 q217) :); (Tropic.Lin.finish q10 q23 true q15 false (Tropic.Pack.spot (Nat.pow 27 5))
     (Tropic.spot_intro q10 q23 5 q15 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 27)) (Tropic.Pack.spot (Nat.pow 27 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.spot (Nat.pow 27 7)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27))))) (Tropic.Lin.plus _ _ _ _ _ q215 _ q218) 0 (@Tropic.checked q10 q23 _ 27 rfl rfl) q221 :) :);
     have q224 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q210) (Tropic.Step.cmp_link _ q34 _ _ q97 q98) :); have q225 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q23 5 q15 27 rfl rfl) _ _ q184
     (Classical.byContradiction q223) q224 (Tropic.Mag.twoMark q10 q36) :); have q226 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q132 _ q187) _ (Tropic.Mag.plus _ _ _ _ q211 _ q225) :);
     have q227 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q23 14 q19 27 rfl rfl) _ _ (Tropic.spot_intro q10 q23 23 q5 27 rfl rfl) q173 q40 _ (Tropic.Mag.plus _ _ _ _ q183 _ q226) (@Tropic.checked q10 q23 _ 27 rfl rfl) :);
     (Tropic.Mag.finish _ _ q227 :) :); have q232 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q10 q23 16 q4 27 rfl rfl) (Classical.byContradiction q119) :); have q236 := (fun (q234 : Tropic.Good q10 true true q3) =>
     Tropic.Step.promo_sign _ _ _ _ q32 (@Iff.mp _ _ (@Tropic.Step.inv_good q10 _ q3 rfl _ _) q234) :); have q238 := (fun (q229 : ¬Tropic.Cmp q10 q34 q3 q2) => have q231 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q10 q23 18 q2 27 rfl rfl) q229 :); have q233 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))) q231 (Tropic.Pack.spot (Nat.pow 27 16)) q232 :); (Tropic.Lin.finish q10 q23 true q3 true
     (Tropic.Pack.spot (Nat.pow 27 22)) (Tropic.spot_intro q10 q23 22 q3 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.Pack.spot (Nat.pow 27 22)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))) (Tropic.Pack.spot (Nat.pow 27 16)))) (Tropic.Lin.plus _ _ _ _ _ q230 _ q233) 0
     (@Tropic.checked q10 q23 _ 27 rfl rfl) q236 :) :); have q239 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q23 22 q3 27 rfl rfl) _ _ (Tropic.spot_intro q10 q23 18 q2 27 rfl rfl) (Classical.byContradiction q238) q77
     (Tropic.Mag.rootMark q10 q34) :); have q240 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q198) _ q239 :); have q241 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q23 q34 _
     (@Tropic.Mag.negUnit q10 q23 _ q196)) _ q240 :); have q242 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q10 q23 1 q11 27 rfl rfl) q228 q197 _ q241 (@Tropic.checked q10 q23 _ 27 rfl rfl) :);
     (Tropic.Mag.finish _ _ q242 :) :); have q247 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q24 q243) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))
     (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q244 q246) :); (Tropic.Lin.finish q10 q23 true q12 true (Tropic.Pack.spot (Nat.pow 27 0)) (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) 2)
                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                          (Nat.pow 27 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))))
                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q247) 1
                                                          (@Tropic.checked q10 q23 _ 27 rfl rfl) q250 :)
   exact Classical.byContradiction q252)

def due (w d : ℝˢ) :=
  (s.m z.n : ℝˢ) * amp s *
    (w + s.m z.n * (d + z.coeff * trouble s) + z.coeff * (z.fader)^6 / s.ell)

lemma due_value (hs : s.Mod Ceiling) {d} (md : Ceiling.Mod d)
    {w y} (my : Ceiling.Mod y) (h : w / z.n =ₐ[Ceiling.v] y) :
    due z s w d / (z.n : ℝˢ)^2 =ₐ[Ceiling.v]
      y*s.nu + z.coeff*s.self + s.t*s.nu*d := by
  let k := amp s*d + amp s*trouble s*z.coeff
  have m := amp_mod s hs
  have mt : Ceiling.Mod s.t := by (set_option backward.isDefEq.respectTransparency false in
                                   have q2 := fun (q1 : ¬Scale.Mod Ceiling (Slot.t s)) => q1 (And.right (@And.right _ _ hs))
                                   exact Classical.byContradiction q2)
  have l := dep_eq z s
  have ml : Ceiling.Mod (dep z s) := by (set_option backward.isDefEq.respectTransparency false in
                                         let q2 := dep z s
                                         have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                         let q6 := Tropic.Step.one q5
                                         have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 50) q6) (@Iff.refl _) q3
                                         have q8 := Tropic.Step.cmp_link q5 (Scale.v (EjS 50)) (Ej 50) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                         let q10 := Tropic.Step.two q5
                                         have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => q2 - Slot.t s) fun h => Slot.t s) }) 2
                                           (q2 - Slot.t s) 7 rfl rfl
                                         have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => q2 - Slot.t s) fun h => Slot.t s) }) 3
                                           (Slot.t s) 7 rfl rfl
                                         have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => q2 - Slot.t s) fun h => Slot.t s) }) 1 q2 7 rfl rfl
                                         have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (Tropic.Op.subRow q5 q2 (Slot.t s))
                                         have q15 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                         have q18 := Tropic.Op.ltNot q5 (Tropic.Step.zero q5) (Slot.t s)
                                         have q20 := fun (q17 : Tropic.Good q5 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) q18 (Slot.t_pos s) (Tropic.Step.of_zero q5 (Slot.t s) true q17)
                                         have q21 := Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) mt q20 (Tropic.Mag.rootMark q5 (Scale.v Ceiling))
                                         have q29 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => q2 - Slot.t s) fun h => Slot.t s) }) 0 q6 7 rfl rfl
                                         have q30 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v Ceiling) q6 (q2 - Slot.t s)) (@Iff.refl _) l
                                         have q33 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => q2 - Slot.t s) fun h => Slot.t s) }) (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                         have q35 := fun (q1 : ¬Scale.Mod Ceiling q2) => have q24 := (fun (q16 : Tropic.Cmp q5 q10 q2 (Slot.t s)) => have q22 := (Tropic.Mag.plus _ _ _ _ q21 _
                                           (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 _ _ q12 q16 (@Tropic.Step.cmp_z q5 _ q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) _ _ q13 q1 q8 _ q22 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q23 :) :); have q27 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2
                                           (q2 - Slot.t s)) => have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q24) (Tropic.Pack.spot (Nat.pow 7 2))
                                           (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q9) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q15 _ q25) 0
                                           (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v Ceiling) q2 q6 q1) :) :); have q28 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) (Tropic.Step.cmp_z q5
                                           (Scale.v Ceiling) q2 q6 q1) :); have q31 := (Tropic.Mag.strong _ _ (Scale.v Ceiling) _ _ _ q11 _ _ q29 q30 q28 :); have q32 := (Tropic.Mag.plus _ _ _ _ q31 _
                                           (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 _ _ q11 (Classical.byContradiction q27) (Tropic.Step.cmp_z q5 (Scale.v Ceiling) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :);
                                           have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q13 q1 q8 _ q32 q33 :); (Tropic.Mag.finish _ _ q34 :)
                                         exact Classical.byContradiction q35)
  have mk : Ceiling.Mod k := by unfold k; (set_option backward.isDefEq.respectTransparency false in
                                           let q2 := amp s * d
                                           let q3 := amp s * trouble s * coeff z
                                           let q4 := q2 + q3
                                           have q5 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                           have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                           have q8 := @Iff.mp _ (¬Tropic.Cmp q7 (Ej 0) (Ej 50) (Tropic.Step.one q7)) (@Iff.refl _) q5
                                           have q9 := Tropic.Step.cmp_link q7 (Scale.v (EjS 50)) (Ej 50) (Tropic.Step.one q7) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                           let q10 := Scale.v Ceiling
                                           have q11 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => q4) (Tropic.fork q7 2 (fun h => amp s * trouble s)
                                                                                 fun h => coeff z)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q3) fun h => q2) (Tropic.fork q7 6 (fun h => amp s) fun h => d)) }) 0
                                             (Tropic.Step.one q7) 13 rfl rfl
                                           have q12 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q11)
                                           let q14 := Tropic.Step.two q7
                                           have q15 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => q4) (Tropic.fork q7 2 (fun h => amp s * trouble s)
                                                                                 fun h => coeff z)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q3) fun h => q2) (Tropic.fork q7 6 (fun h => amp s) fun h => d)) }) 5 q2 13 rfl rfl
                                           have q16 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => q4) (Tropic.fork q7 2 (fun h => amp s * trouble s)
                                                                                 fun h => coeff z)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q3) fun h => q2) (Tropic.fork q7 6 (fun h => amp s) fun h => d)) }) 4 q3 13 rfl rfl
                                           have q17 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => q4) (Tropic.fork q7 2 (fun h => amp s * trouble s)
                                                                                 fun h => coeff z)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q3) fun h => q2) (Tropic.fork q7 6 (fun h => amp s) fun h => d)) }) 1 q4 13 rfl rfl
                                           have q18 := Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 (@Eq.refl (Obj.El (fixed ℝ)) q4)
                                           have q19 := Tropic.Lin.ofZero _ _ false q4 _ (Tropic.Lin.rzNeg _ _ _ q18)
                                           have q22 := Tropic.Mag.ofUnit q7 ({ base := 13, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => q4) (Tropic.fork q7 2 (fun h => amp s * trouble s)
                                                                                 fun h => coeff z)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q3) fun h => q2) (Tropic.fork q7 6 (fun h => amp s) fun h => d)) }) q10 (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 13 0))) q12
                                           have q40 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => q4) (Tropic.fork q7 2 (fun h => amp s * trouble s)
                                                                                 fun h => coeff z)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q3) fun h => q2) (Tropic.fork q7 6 (fun h => amp s) fun h => d)) }) 2
                                             (amp s * trouble s) 13 rfl rfl
                                           have q41 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => q4) (Tropic.fork q7 2 (fun h => amp s * trouble s)
                                                                                 fun h => coeff z)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q3) fun h => q2) (Tropic.fork q7 6 (fun h => amp s) fun h => d)) }) 3 (coeff z) 13 rfl rfl
                                           have q56 := Tropic.checked q7 ({ base := 13, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => q4) (Tropic.fork q7 2 (fun h => amp s * trouble s)
                                                                              fun h => coeff z)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q3) fun h => q2) (Tropic.fork q7 6 (fun h => amp s) fun h => d)) }) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))))) 13 rfl rfl
                                           have q58 := fun (q1 : ¬Scale.Mod Ceiling q4) => have q24 := (Tropic.Step.cmp_z q7 q10 q4 (Tropic.Step.one q7) q1 :); have q35 := (fun (q20 : Tropic.Cmp q7 q14 q4 q2) =>
                                             have q21 := (Tropic.Mag.ofUnit _ _ q10 _ (@Tropic.Mag.ofMul q7 _ _ _ (@Tropic.spot_intro q7 _ 6 _ 13 rfl rfl) d _ (@Tropic.spot_intro q7 _ 7 d 13 rfl rfl) q2 _ q15 rfl
                                             (@Tropic.Step.cmp_link q7 q14 q4 q2 q20 (@Tropic.Step.cmp_z q7 q10 q4 _ q1))) :); have q26 := (fun (q23 : Tropic.Good q7 false false d) => Tropic.Step.cmp_link _ _ _ _ q20 q24
                                             (Tropic.Step.prod_right q7 (amp s) d q2 rfl q23) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 7 d 13 rfl rfl) _ _ q11 md q26 (Tropic.Mag.rootMark q7 q10) :);
                                             have q30 := (fun (q28 : Tropic.Good q7 false false (amp s)) => Tropic.Step.cmp_link _ _ _ _ q20 q24 (Tropic.Step.prod_left q7 (amp s) d q2 rfl q28) :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (@Tropic.spot_intro q7 _ 6 _ 13 rfl rfl) _ _ q11 (@And.left _ _ m) q30 (Tropic.Mag.rootMark q7 q10) :); have q32 := (Tropic.Mag.plus _ _ _ _ q31 _
                                             (@Tropic.Mag.weak q7 _ q10 q14 q4 _ q17 q2 _ q15 q20 q24 (@Tropic.Mag.twoMark q7 q10)) :); have q33 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q22 _ q21) _
                                             (Tropic.Mag.plus _ _ _ _ q27 _ q32) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q17 q1 q9 _ q33 (@Tropic.checked q7 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q34 :) :);
                                             have q38 := (fun (q13 : ¬Tropic.Cmp q7 q14 q4 q3) => have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q15 q35) (Tropic.Pack.spot
                                             (Nat.pow 13 4)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q16 q13) :); (Tropic.Lin.finish q7
                                             ({ base := 13, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => q4) (Tropic.fork q7 2 (fun h => amp s * trouble s) fun h => coeff z))
                                                  (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q3) fun h => q2) (Tropic.fork q7 6 (fun h => amp s) fun h => d)) }) false q4 false (Tropic.Pack.spot (Nat.pow 13 1))
                                             (@Tropic.spot_intro q7 _ 1 q4 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q36) 0
                                             (@Tropic.checked q7 _ _ 13 rfl rfl) q24 :) :); have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q24 :); have q42 := (Tropic.Mag.ofMul _ _ _ _ q40 _ _ q41 _ _ q16
                                             (@Eq.refl (Obj.El (fixed ℝ)) q3) q39 :); have q43 := (Tropic.Mag.ofUnit _ _ q10 _ q42 :); have q47 := (fun (q44 : Tropic.Good q7 false false (amp s * trouble s)) =>
                                             have q45 := (Tropic.Step.prod_left q7 (amp s * trouble s) (coeff z) q3 rfl q44 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q24 q45 :) :);
                                             have q48 := (Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ q11 (@And.right _ _ (@And.right _ _ m)) q47 (Tropic.Mag.rootMark q7 q10) :); have q52 := (fun (q49 : Tropic.Good q7 false false (coeff z)) =>
                                             have q50 := (Tropic.Step.prod_right q7 (amp s * trouble s) (coeff z) q3 rfl q49 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q24 q50 :) :);
                                             have q53 := (Tropic.Mag.weak _ _ _ q14 _ _ q41 _ _ q11 (coefficient z) q52 (Tropic.Mag.twoMark q7 q10) :); have q54 := (Tropic.Mag.plus _ _ _ _ q53 _
                                             (@Tropic.Mag.weak q7 _ q10 q14 q4 _ q17 q3 _ q16 (Classical.byContradiction q38) q24 (Tropic.Mag.twoMark q7 q10)) :); have q55 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q22 _ q43) _
                                             (Tropic.Mag.plus _ _ _ _ q48 _ q54) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q17 q1 q9 _ q55 q56 :); (Tropic.Mag.finish _ _ q57 :)
                                           exact Classical.byContradiction q58)
  have small : (amp s / s.ell)*z.coeff*((z.fader)^6/z.n) =ₐ[Ceiling.v] 0 := by (set_option backward.isDefEq.respectTransparency false in
                                                                                rename_i qi1
                                                                                let q2 := Scale.v Ceiling
                                                                                let q3 := amp s / Slot.ell s * coeff z
                                                                                let q4 := fader z ^ 6
                                                                                let q5 := q4 / hnatCast (n z)
                                                                                let q6 := q3 * q5
                                                                                have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                let q8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                                let q9 := Tropic.Step.one q8
                                                                                let q10 := HB.ell (Slot.I s)
                                                                                let q11 := q6 - 0
                                                                                let q12 : (Tropic.Basis q8) := { base := 19, env := Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => Tropic.Op.sub q8 q9 (fader z))
                                                                                                                   (Tropic.fork q8 1 (fun h => fader z) fun h => q9)) (Tropic.fork q8 3 (fun h => Tropic.Op.sub q8 q9 q10) (Tropic.fork q8 4
                                                                                                                   (fun h => q10) fun h => q11))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => Tropic.Step.zero q8) (Tropic.fork q8 7 (fun h =>
                                                                                  q6) fun h => q5)) (Tropic.fork q8 9 (fun h => amp s / Slot.ell s) (Tropic.fork q8 10 (fun h => coeff z) fun h => q3))) }
                                                                                have q13 := Tropic.spot_intro q8 q12 0 (Tropic.Op.sub q8 q9 (fader z)) 19 rfl rfl
                                                                                have q14 := Tropic.Lin.radd _ _ _ _ q13 _ _ (Tropic.spot_intro q8 q12 1 (fader z) 19 rfl rfl) _ _ (Tropic.spot_intro q8 q12 2 q9 19 rfl rfl)
                                                                                  (Tropic.Op.subRow q8 q9 (fader z))
                                                                                have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q8 q12 _ _ (@Tropic.spot_intro q8 q12 3 _ 19 rfl rfl) q10 _
                                                                                  (@Tropic.spot_intro q8 q12 4 q10 19 rfl rfl) q9 _ (Tropic.spot_intro q8 q12 2 q9 19 rfl rfl) (@Tropic.Op.subRow q8 q9 q10))
                                                                                have q16 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
                                                                                have q20 := @Iff.mp _ (¬Tropic.Cmp q8 q2 (hnatCast (n z)) (hnatCast (high z).T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
                                                                                have q22 := fun (q19 : Tropic.Good q8 false false (Tropic.Op.inv q8 (hnatCast (n z)))) => have q21 := (Iff.mp (@Tropic.Step.inv_good q8 _ _ rfl _ _) q19 :);
                                                                                  (Tropic.Step.cmp_z _ _ _ _ q20 q21 :)
                                                                                have q24 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q12 2 q9 19 rfl rfl)
                                                                                have q25 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q24)
                                                                                have q26 := Tropic.spot_intro q8 q12 9 (amp s / Slot.ell s) 19 rfl rfl
                                                                                let q29 := Tropic.Step.two q8
                                                                                have q30 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q8 q12 _ (@Tropic.Lin.radd q8 q12 q11 _ (Tropic.spot_intro q8 q12 5 q11 19 rfl rfl) _ _
                                                                                  (@Tropic.spot_intro q8 q12 6 _ 19 rfl rfl) q6 _ (@Tropic.spot_intro q8 q12 7 q6 19 rfl rfl) (@Tropic.Op.subRow q8 q6 _)))
                                                                                have q31 := Tropic.spot_intro q8 q12 6 (Tropic.Step.zero q8) 19 rfl rfl
                                                                                have q32 := Tropic.Lin.ofGood _ _ false q11 false _ _ q31 rfl
                                                                                have q37 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v (high z).r) (Scale.v (high z).h) q9) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
                                                                                have q38 := Tropic.Step.cmp_link q8 (Q 400000000) (Scale.v (high z).h) q9 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q37)
                                                                                have q72 := @Iff.mp (1 ≤ fader z) (Tropic.Good q8 true true (Tropic.Op.sub q8 q9 (fader z))) (Tropic.Op.leSub q8 q9 (fader z)) (@And.left _ _ (@wax z qi1))
                                                                                have q75 := fun (q73 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q9 q10)) => @Iff.mp (q10 < 1) _ (Tropic.Op.ltNot q8 q10 q9) (Slot.ell_lt s) (@Iff.mpr _ _
                                                                                  (@Tropic.Op.leSub q8 q9 q10) (@Tropic.Step.sign_cover q8 _ q73))
                                                                                have q76 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q8 q12 3 _ 19 rfl rfl) (Classical.byContradiction q75)
                                                                                have q77 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q13 q72) (Tropic.Pack.spot
                                                                                  (Nat.pow 19 3)) q76
                                                                                have q79 := fun (q1 : ¬AlmostEq q2 q6 0) => have q36 := (fun (q35 : ¬Tropic.Cmp q8 q2 q9 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q35) :);
                                                                                  have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q38 :); have q41 := (fun (q28 : ¬Tropic.Cmp q8 q29 q11 q6) =>
                                                                                  have q33 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q12 7 q6 19 rfl rfl) q28 :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                                  (Nat.pow 19 6)) q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q33 :); (Tropic.Lin.finish q8 q12 false q11 true (Tropic.Pack.spot (Nat.pow 19 5))
                                                                                  (Tropic.spot_intro q8 q12 5 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5))
                                                                                  (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6))
                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q34) 0 (@Tropic.checked q8 q12 _ 19 rfl rfl) q39 :) :);
                                                                                  have q43 := (fun (q27 : Tropic.Good q8 false false q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q39
                                                                                  (Tropic.Step.prod_left q8 q3 q5 q6 rfl q27) :); have q44 := (Tropic.Mag.ofMul _ _ _ _ q26 _ _ (Tropic.spot_intro q8 q12 10 (coeff z) 19 rfl rfl) _ _
                                                                                  (Tropic.spot_intro q8 q12 11 q3 19 rfl rfl) rfl q43 :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q39 :);
                                                                                  have q46 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q12 11 q3 19 rfl rfl) _ _ (Tropic.spot_intro q8 q12 8 q5 19 rfl rfl) _ _
                                                                                  (Tropic.spot_intro q8 q12 7 q6 19 rfl rfl) rfl q45 :); have q47 := (Tropic.Mag.ofUnit _ _ q2 _ q44 :); have q48 := (Tropic.Mag.ofUnit _ _ q2 _ q46 :);
                                                                                  have q49 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q25 2) _ (Tropic.Mag.plus _ _ _ _ q47 _ q48) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                  (Tropic.spot_intro q8 q12 2 q9 19 rfl rfl) _ _ (Tropic.spot_intro q8 q12 5 q11 19 rfl rfl) (Classical.byContradiction q36) q38 (Tropic.Mag.rootMark q8 q2) :);
                                                                                  have q54 := (fun (q51 : Tropic.Good q8 false false (amp s / Slot.ell s)) => have q52 := (Tropic.Step.prod_left q8 (amp s / Slot.ell s)
                                                                                  (coeff z) q3 rfl q51 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q39 (Tropic.Step.prod_left q8 q3 q5 q6 rfl q52) :) :);
                                                                                  have q55 := (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ (Tropic.spot_intro q8 q12 2 q9 19 rfl rfl) (@And.left _ _ (@And.right _ _ m)) q54
                                                                                  (Tropic.Mag.rootMark q8 q2) :); have q59 := (fun (q56 : Tropic.Good q8 false false (coeff z)) => have q57 := (Tropic.Step.prod_right q8 (amp s / Slot.ell s)
                                                                                  (coeff z) q3 rfl q56 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q39 (Tropic.Step.prod_left q8 q3 q5 q6 rfl q57) :) :);
                                                                                  have q60 := (Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q8 q12 10 (coeff z) 19 rfl rfl) _ _ (Tropic.spot_intro q8 q12 2 q9 19 rfl rfl)
                                                                                  (coefficient z) q59 (Tropic.Mag.twoMark q8 q2) :); have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q12 5 q11 19 rfl rfl) _ _
                                                                                  (Tropic.spot_intro q8 q12 7 q6 19 rfl rfl) (Classical.byContradiction q41) q39 (Tropic.Mag.twoMark q8 q2) :); have q62 := (Tropic.Mag.plus _ _ _ _
                                                                                  (Tropic.Mag.plus _ _ _ _ q50 _ q55) _ (Tropic.Mag.plus _ _ _ _ q60 _ q61) :); have q64 := (fun (q23 : ¬Tropic.Good q8 false false q5) =>
                                                                                  have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q12 8 q5 19 rfl rfl) _ _ (Tropic.spot_intro q8 q12 2 q9 19 rfl rfl) (@Iff.mp _ _
                                                                                  (@Iff.refl _) (@And.right _ _ (@wax z qi1))) q23 _ (Tropic.Mag.plus _ _ _ _ q49 _ q62) (@Tropic.checked q8 q12 _ 19 rfl rfl) :);
                                                                                  (Tropic.Mag.finish _ _ q63 :) :); have q66 := (fun (q18 : ¬Tropic.Good q8 false false q4) => Tropic.Step.prod_nz q8 q4 (Tropic.Op.inv q8 (hnatCast (n z))) q5
                                                                                  (Tropic.Op.divRow q8 q4 (hnatCast (n z))) q18 q22 (Classical.byContradiction q64) :); have q67 := (@Iff.mp (Tropic.Good q8 false false q4)
                                                                                  (Tropic.Good q8 false false (fader z)) (Tropic.Step.pow_zero_link q8 (fader z) q4 5 rfl) (Classical.byContradiction q66) :); have q69 := (fun
                                                                                  (q17 : Tropic.Promo q8 true q10 (fader z)) => Tropic.Step.promo_sign _ _ _ _ q17 (Tropic.Step.of_zero q8 (fader z) true q67) :);
                                                                                  have q70 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q12 1 (fader z) 19 rfl rfl) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ _ q16
                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) q70 :);
                                                                                  (Tropic.Lin.finish q8 q12 true q10 true (Tropic.Pack.spot (Nat.pow 19 4)) (@Tropic.spot_intro _ _ 4 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap
                                                                                     (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot
                                                                                     (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus
                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Lin.plus _ _ _ _ _ q71 _ q77) 0
                                                                                     (@Tropic.checked q8 q12 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 _ q10) (@HB.ell_pos _)) :)
                                                                                exact Classical.byContradiction q79)
  rw [show due z s w d / (z.n : ℝˢ)^2 = dep z s * ((w/z.n)*amp s + dep z s*k +
        (amp s / s.ell)*z.coeff*((z.fader)^6/z.n)) by unfold k due dep; ring,
    show y*s.nu + z.coeff*s.self + s.t*s.nu*d =
      s.t * (y*amp s + s.t*k + 0) by unfold k trouble amp Slot.self Slot.nu; ring]
  exact l.mul (((h.mul_right m.1).add (l.mul_right mk)).add small) ml (by (set_option backward.isDefEq.respectTransparency false in
                                                                           let q2 := Scale.v Ceiling
                                                                           let q3 := w / hnatCast (n z)
                                                                           let q4 := q3 * amp s
                                                                           let q5 := dep z s * k
                                                                           let q6 := amp s / Slot.ell s * coeff z * (fader z ^ 6 / hnatCast (n z))
                                                                           let q7 := q4 + q5 + q6
                                                                           have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                           let q9 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                                           have q10 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v (high z).r) (Scale.v (high z).h) (Tropic.Step.one q9)) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
                                                                           have q11 := Tropic.Step.cmp_link q9 (Q 400000000) (Scale.v (high z).h) (Tropic.Step.one q9) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                           let q13 := Tropic.Step.two q9
                                                                           let q14 : (Tropic.Basis q9) := { base := 15, env := Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => Tropic.Step.one q9) (Tropic.fork q9 1 (fun h =>
                                                                                                              q7) fun h => q6 - 0)) (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => q4) fun h => q5) (Tropic.fork q9 5 (fun h => q4 + q5) fun h =>
                                                                                                              q6))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => Tropic.Step.zero q9) (Tropic.fork q9 8 (fun h => q3) fun h => amp s))
                                                                             (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => y) fun h => q3 - y) (Tropic.fork q9 12 (fun h => dep z s) fun h => k))) }
                                                                           have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q14 5 (q4 + q5) 15 rfl rfl) _ _ (Tropic.spot_intro q9 q14 6 q6 15 rfl rfl) _ _
                                                                             (Tropic.spot_intro q9 q14 1 q7 15 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q7)
                                                                           have q16 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q9 q14 _ _ (@Tropic.spot_intro q9 q14 2 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q9 q14 7 _ 15 rfl rfl) q6 _
                                                                             (Tropic.spot_intro q9 q14 6 q6 15 rfl rfl) (@Tropic.Op.subRow q9 q6 _))
                                                                           have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
                                                                           have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 _ _ (@Tropic.Lin.radd q9 _ q4 _ (@Tropic.spot_intro q9 _ 3 q4 15 rfl rfl) q5 _
                                                                             (@Tropic.spot_intro q9 _ 4 q5 15 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 5 _ 15 rfl rfl) rfl)) _ q17
                                                                           have q19 := Tropic.spot_intro q9 q14 7 (Tropic.Step.zero q9) 15 rfl rfl
                                                                           have q20 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q18) (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Lin.ofGood _ _ false q7 false _ _ q19 rfl)
                                                                           have q22 := Tropic.spot_intro q9 q14 0 (Tropic.Step.one q9) 15 rfl rfl
                                                                           have q23 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q22)
                                                                           have q27 := Tropic.Lin.ofZero _ _ false q3 _ (@Tropic.Lin.rzNeg q9 q14 _ (@Tropic.Lin.radd q9 q14 _ _ (Tropic.spot_intro q9 q14 11 (q3 - y) 15 rfl rfl) y _
                                                                             (@Tropic.spot_intro q9 q14 10 y 15 rfl rfl) q3 _ (Tropic.spot_intro q9 q14 8 q3 15 rfl rfl) (@Tropic.Op.subRow q9 q3 y)))
                                                                           have q34 := Tropic.Mag.ofUnit _ _ q2 _ q23
                                                                           have q78 := @Iff.mp _ (¬Tropic.Cmp q9 q2 (Tropic.Step.one q9) (q6 - 0)) (@Iff.refl _) small
                                                                           have q81 := Tropic.checked q9 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                             (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl
                                                                           have q83 := fun (q1 : ¬Grow q2 q7 1) => have q24 := (Tropic.Step.cmp_z q9 q2 q7 (Tropic.Step.one q9) q1 :); have q55 := (fun (q21 : Tropic.Cmp q9 q13 q7 q4) =>
                                                                             have q25 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q14 8 q3 15 rfl rfl) _ _ (Tropic.spot_intro q9 q14 9 (amp s) 15 rfl rfl) _ _
                                                                             (Tropic.spot_intro q9 q14 3 q4 15 rfl rfl) rfl (Tropic.Step.cmp_link _ _ _ _ q21 q24) :); have q31 := (fun (q29 : Tropic.Good q9 false false q3) =>
                                                                             Tropic.Step.cmp_link _ _ _ _ q21 q24 (Tropic.Step.prod_left q9 q3 (amp s) q4 rfl q29) :); have q33 := (Tropic.Mag.ofUnit _ _ q2 _ q25 :); have q38 := (fun
                                                                             (q36 : Tropic.Good q9 false false (amp s)) => Tropic.Step.cmp_link _ _ _ _ q21 q24 (Tropic.Step.prod_right q9 q3 (amp s) q4 rfl q36) :);
                                                                             have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q14 9 (amp s) 15 rfl rfl) _ _ q22 (@And.left _ _ m) q38 (Tropic.Mag.rootMark q9 q2) :);
                                                                             have q43 := (fun (q28 : Tropic.Cmp q9 q13 q3 y) => have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q14 10 y 15 rfl rfl) _ _ q22 my
                                                                             (Tropic.Step.cmp_link _ _ _ _ q28 q31) (Tropic.Mag.rootMark q9 q2) :); have q35 := (Tropic.Mag.plus _ _ _ _ q33 _ q32 :);
                                                                             have q40 := (Tropic.Mag.plus _ _ _ _ q39 _ (@Tropic.Mag.plus q9 q14 q2 _ (@Tropic.Mag.weak q9 q14 q2 q13 q7 _ (Tropic.spot_intro q9 q14 1 q7 15 rfl rfl) q4 _
                                                                             (Tropic.spot_intro q9 q14 3 q4 15 rfl rfl) q21 q24 (@Tropic.Mag.twoMark q9 q2)) _ (@Tropic.Mag.weak q9 q14 q2 q13 q3 _
                                                                             (Tropic.spot_intro q9 q14 8 q3 15 rfl rfl) y _ (Tropic.spot_intro q9 q14 10 y 15 rfl rfl) q28 q31 (@Tropic.Mag.twoMark q9 q2))) :);
                                                                             have q41 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q34 _ q35) _ q40 :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _
                                                                             (Tropic.spot_intro q9 q14 1 q7 15 rfl rfl) q1 q11 _ q41 (@Tropic.checked q9 q14 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :) :);
                                                                             have q44 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q14 10 y 15 rfl rfl) q43 :); have q48 := (fun (q26 : ¬Tropic.Cmp q9 q13 q3 (q3 - y)) =>
                                                                             have q45 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q14 11 (q3 - y) 15 rfl rfl) q26 :); have q46 := (Tropic.Lin.plus _ _ _ _
                                                                             (Tropic.Pack.spot (Nat.pow 15 10)) q44 (Tropic.Pack.spot (Nat.pow 15 11)) q45 :); (Tropic.Lin.finish q9 q14 false q3 false (Tropic.Pack.spot (Nat.pow 15 8))
                                                                             (Tropic.spot_intro q9 q14 8 q3 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11))
                                                                             (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot
                                                                             (Nat.pow 15 11)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q46) 0 (@Tropic.checked q9 q14 _ 15 rfl rfl) q31 :) :); have q49 := (Tropic.Step.cmp_link _ _ _ _
                                                                             (Classical.byContradiction q48) q31 :); have q50 := (Tropic.Mag.strong _ _ q2 _ _ _ (Tropic.spot_intro q9 q14 11 (q3 - y) 15 rfl rfl) _ _ q22 (@Iff.mp _ _
                                                                             (@Iff.refl _) h) q49 :); have q51 := (Tropic.Mag.plus _ _ _ _ q33 _ q50 :); have q52 := (Tropic.Mag.plus _ _ _ _ q39 _ (@Tropic.Mag.plus q9 q14 q2 _
                                                                             (@Tropic.Mag.weak q9 q14 q2 q13 q7 _ (Tropic.spot_intro q9 q14 1 q7 15 rfl rfl) q4 _ (Tropic.spot_intro q9 q14 3 q4 15 rfl rfl) q21 q24
                                                                             (@Tropic.Mag.twoMark q9 q2)) _ (@Tropic.Mag.weak q9 q14 q2 q13 q3 _ (Tropic.spot_intro q9 q14 8 q3 15 rfl rfl) _ _ (Tropic.spot_intro q9 q14 11
                                                                             (q3 - y) 15 rfl rfl) (Classical.byContradiction q48) q31 (@Tropic.Mag.twoMark q9 q2))) :); have q53 := (Tropic.Mag.plus _ _ _ _
                                                                             (Tropic.Mag.plus _ _ _ _ q34 _ q51) _ q52 :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q9 q14 1 q7 15 rfl rfl) q1 q11 _ q53
                                                                             (@Tropic.checked q9 q14 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q54 :) :); have q56 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                             (Tropic.spot_intro q9 q14 3 q4 15 rfl rfl) q55 :); have q70 := (fun (q57 : Tropic.Cmp q9 q13 q7 q5) => have q58 := (Tropic.Mag.plus _ _ _ _ q34 _
                                                                             (@Tropic.Mag.ofUnit q9 q14 q2 _ (@Tropic.Mag.ofMul q9 q14 _ _ (@Tropic.spot_intro q9 q14 12 _ 15 rfl rfl) k _ (@Tropic.spot_intro q9 q14 13 k 15 rfl rfl) q5 _
                                                                             (Tropic.spot_intro q9 q14 4 q5 15 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q13 q7 q5 q57 q24))) :); have q61 := (fun (q59 : Tropic.Good q9 false false k) =>
                                                                             Tropic.Step.cmp_link _ _ _ _ q57 q24 (Tropic.Step.prod_right q9 (dep z s) k q5 rfl q59) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                             (Tropic.spot_intro q9 q14 13 k 15 rfl rfl) _ _ q22 mk q61 (Tropic.Mag.rootMark q9 q2) :); have q65 := (fun (q63 : Tropic.Good q9 false false (dep z s)) =>
                                                                             Tropic.Step.cmp_link _ _ _ _ q57 q24 (Tropic.Step.prod_left q9 (dep z s) k q5 rfl q63) :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q14 12
                                                                             (dep z s) 15 rfl rfl) _ _ q22 ml q65 (Tropic.Mag.rootMark q9 q2) :); have q67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q14 1 q7 15 rfl rfl) _ _
                                                                             (Tropic.spot_intro q9 q14 4 q5 15 rfl rfl) q57 q24 (Tropic.Mag.twoMark q9 q2) :); have q68 := (Tropic.Mag.plus _ _ _ _ q62 _
                                                                             (Tropic.Mag.plus _ _ _ _ q66 _ q67) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q9 q14 1 q7 15 rfl rfl) q1 q11 _
                                                                             (Tropic.Mag.plus _ _ _ _ q58 _ q68) (@Tropic.checked q9 q14 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q69 :) :);
                                                                             have q71 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q14 4 q5 15 rfl rfl) q70 :); have q76 := (fun (q12 : ¬Tropic.Cmp q9 q13 q7 (q6 - 0)) =>
                                                                             have q72 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q9 q14 2 _ 15 rfl rfl) q12 :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                             (Nat.pow 15 4)) q71 (Tropic.Pack.spot (Nat.pow 15 2)) q72 :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 3)) q56 _ q73 :);
                                                                             (Tropic.Lin.finish q9 q14 false q7 false (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q9 _ 1 q7 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot
                                                                             (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
                                                                             (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))))) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                             (Nat.pow 15 3)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q74) 0
                                                                             (@Tropic.checked q9 q14 _ 15 rfl rfl) q24 :) :); have q77 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q76) q24 :);
                                                                             have q79 := (Tropic.Mag.strong _ _ q2 _ _ _ (Tropic.spot_intro q9 q14 2 (q6 - 0) 15 rfl rfl) _ _ q22 q78 q77 :); have q80 := (Tropic.Mag.plus _ _ _ _ q79 _
                                                                             (@Tropic.Mag.weak q9 q14 q2 q13 q7 _ (Tropic.spot_intro q9 q14 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q9 q14 2 (q6 - 0) 15 rfl rfl)
                                                                             (Classical.byContradiction q76) q24 (Tropic.Mag.twoMark q9 q2)) :); have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _
                                                                             (Tropic.spot_intro q9 q14 1 q7 15 rfl rfl) q1 q11 _ q80 q81 :); (Tropic.Mag.finish _ _ q82 :)
                                                                           exact Classical.byContradiction q83))

end Playhouse

end OAI.NumberTheory.EllipticRank.Casting
