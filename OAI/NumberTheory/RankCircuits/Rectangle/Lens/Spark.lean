-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Columns
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Wake

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {a b : Mode}
variable (hp : z.Has p) (hs : z.Live s)
variable (ha : z.Valid a) (hb : z.Valid b)

include hp hs ha

lemma tiny_power {e : ℕˢ} (l : z.fare p e =ₐ[z.G.v] 0) :
    (z.rowPower s p a e).range = ⊤ := by
  have ml : z.load e =ₐ[z.G.v] 0 := by rw [z.fare_eq] at l; (set_option backward.isDefEq.respectTransparency false in
                                                             rename_i qi1 _
                                                             let q2 := z.toSettings
                                                             let q3 := Scale.v q2.G
                                                             let q4 := load z.toParams (hnatCast e)
                                                             let q5 := q4 - 0
                                                             have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                             let q8 : (Hy ℝ) := hintCast (hnatCast e) / hnatCast q2.n
                                                             have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                             let q10 := Tropic.Op.inv q7 2
                                                             let q11 := q4 * HPrime.log p
                                                             let q12 := Tropic.Step.one q7
                                                             let q13 : (Tropic.Basis q7) := { base := 19, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q5) fun h => Tropic.Step.zero q7) (Tropic.fork q7 2 (fun h =>
                                                                                                q8) (Tropic.fork q7 3 (fun h => 1 / 2) fun h => q10))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => Tropic.Op.sub q7 (1 / 2) (HPrime.log p))
                                                               fun h => HPrime.log p) (Tropic.fork q7 7 (fun h => q11 - 0) (Tropic.fork q7 8 (fun h => q11) fun h => q12))) }
                                                             have q14 := Tropic.spot_intro q7 q13 1 (Tropic.Step.zero q7) 19 rfl rfl
                                                             have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 0 q5 19 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro q7 q13 2 q8 19 rfl rfl) (Tropic.Op.subRow q7 q8
                                                               (Tropic.Step.zero q7))
                                                             have q16 := Tropic.Lin.ofZero _ _ false q5 _ (Tropic.Lin.rzNeg _ _ _ q15)
                                                             let q18 := Tropic.Step.two q7
                                                             have q20 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 7 _ 19 rfl rfl) _ _ q14 q11 _
                                                               (Tropic.spot_intro q7 q13 8 q11 19 rfl rfl) (@Tropic.Op.subRow q7 q11 _)))
                                                             have q21 := Tropic.Lin.ofGood _ _ false q11 false _ _ q14 rfl
                                                             let q26 := q2.bar
                                                             have q27 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q26 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                             have q28 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q26 q12 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q27)
                                                             have q31 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q7 q12 2) (Tropic.Op.oneRow q7)
                                                             have q32 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q13 3 (1 / 2) 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 4 q10 19 rfl rfl) _ _ q31
                                                             have q33 := Tropic.Lin.rzPlus _ _ _ q32 _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 5 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q13 6 _ 19 rfl rfl) _ _
                                                               (Tropic.spot_intro q7 q13 3 (1 / 2) 19 rfl rfl) (@Tropic.Op.subRow q7 _ _))
                                                             have q34 := Tropic.spot_intro q7 q13 6 (HPrime.log p) 19 rfl rfl
                                                             have q35 := Tropic.spot_intro q7 q13 5 (Tropic.Op.sub q7 (1 / 2) (HPrime.log p)) 19 rfl rfl
                                                             have q36 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q7 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                                             have q39 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                                                             have q41 := fun (q30 : ¬Tropic.Promo q7 true q10 (HPrime.log p)) => have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))
                                                               (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q34 q30) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q35 q36) :);
                                                               have q38 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q33) _ q37 :);
                                                               (Tropic.Lin.finish q7 q13 true q10 true (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q7 q13 4 q10 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 4)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) q38 0 (@Tropic.checked q7 q13 _ 19 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q39) :)
                                                             have q42 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q41)
                                                             have q45 := fun (q43 : Tropic.Good q7 false false q10) => Tropic.Op.scalePos _ _ _ _ q39 (Tropic.Step.of_zero _ _ true q43)
                                                             have q50 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q13 9 q12 19 rfl rfl)
                                                             have q53 := Tropic.Mag.ofUnit _ _ q3 _ q50
                                                             have q55 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q13 4 q10 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 9 q12 19 rfl rfl) _ _ q39
                                                             have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q7 q13 _ q32 2) _ (@Tropic.Lin.rzTimes q7 q13 _ (@Tropic.Lin.radd q7 q13 _ _ q35 _ _ q34 _ _ (Tropic.spot_intro q7 q13 3
                                                               (1 / 2) 19 rfl rfl) (@Tropic.Op.subRow q7 _ _)) 2)
                                                             have q57 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q55 _ q56)
                                                             have q59 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (@Tropic.Lin.ofGood q7 q13 _ q12 _ _ _ q35 q36) 2
                                                             have q62 := fun (q54 : ¬Tropic.Cmp q7 q18 q12 (HPrime.log p)) => have q58 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))
                                                               (Tropic.Lin.ofSmall _ _ true _ true _ _ q34 q54) 2 :); have q60 := (Tropic.Lin.plus _ _ _ _ _ q57 _ (Tropic.Lin.plus _ _ _ _ _ q58 _ q59) :);
                                                               (Tropic.Lin.finish q7 q13 true q12 true (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q7 q13 9 q12 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 4)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 9)) 1))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 4)) 1))) 2) (Tropic.Pack.times
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) 2)))
                                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 19 5))) 2))) q60 0 (@Tropic.checked q7 q13 _ 19 rfl rfl) (Tropic.Step.pos_one q7) :)
                                                             have q63 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q13 9 q12 19 rfl rfl) _ _ q34 (Classical.byContradiction q62) q28 (Tropic.Mag.twoMark q7 q3)
                                                             have q71 := fun (q1 : ¬AlmostEq q3 q4 0) => have q25 := (fun (q24 : ¬Tropic.Cmp q7 q3 q12 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q24) :); have q29 := (Tropic.Step.cmp_link _ _ _ _
                                                               (Classical.byContradiction q25) q28 :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q13 9 q12 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 0 q5 19 rfl rfl)
                                                               (Classical.byContradiction q25) q28 (Tropic.Mag.rootMark q7 q3) :); have q67 := (fun (q17 : Tropic.Cmp q7 q18 q5 q8) => have q46 := (Tropic.Step.prod_nz q7 q8
                                                               (HPrime.log p) q11 rfl (Tropic.Step.cmp_link _ _ _ _ q17 q29) (Tropic.Step.cmp_link _ q18 _ _ q42 q45) :); have q48 := (fun (q19 : ¬Tropic.Cmp q7 q18 q11 (q11 - 0)) =>
                                                               have q22 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q7 q13 7 _ 19 rfl rfl) q19 :); have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                               (Nat.pow 19 1)) q21 (Tropic.Pack.spot (Nat.pow 19 7)) q22 :); (Tropic.Lin.finish q7 q13 false q11 false (Tropic.Pack.spot (Nat.pow 19 8))
                                                               (Tropic.spot_intro q7 q13 8 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot
                                                               (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 7))))
                                                               (Tropic.Lin.plus _ _ _ _ _ q20 _ q23) 0 (@Tropic.checked q7 q13 _ 19 rfl rfl) q46 :) :); have q49 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q46 :);
                                                               have q52 := (Tropic.Mag.plus _ _ _ _ q51 _ (@Tropic.Mag.ofUnit q7 q13 q3 _ (@Tropic.Mag.negUnit q7 q13 _ (@Tropic.Mag.ofMul q7 q13 q8 _
                                                               (Tropic.spot_intro q7 q13 2 q8 19 rfl rfl) _ _ q34 q11 _ (Tropic.spot_intro q7 q13 8 q11 19 rfl rfl) rfl q46))) :); have q64 := (Tropic.Mag.plus _ _ _ _ q63 _
                                                               (@Tropic.Mag.plus q7 q13 q3 _ (@Tropic.Mag.weak q7 q13 q3 q18 q5 _ (Tropic.spot_intro q7 q13 0 q5 19 rfl rfl) q8 _ (Tropic.spot_intro q7 q13 2 q8 19 rfl rfl) q17 q29
                                                               (Tropic.Mag.twoMark q7 q3)) _ (@Tropic.Mag.weak q7 q13 q3 q18 q11 _ (Tropic.spot_intro q7 q13 8 q11 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q13 7 _ 19 rfl rfl)
                                                               (Classical.byContradiction q48) q46 (Tropic.Mag.twoMark q7 q3))) :); have q65 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q53 _ q52) _ q64 :);
                                                               have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q13 7 _ 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 9 q12 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) l) q49 _ q65
                                                               (@Tropic.checked q7 q13 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :) :); have q68 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                               (Tropic.spot_intro q7 q13 2 q8 19 rfl rfl) q67 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Lin.ofGood _ _ false q5 false _ _ q14 rfl)
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q68 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q16 _ q69) 0
                                                                                                                               (@Tropic.checked q7 q13 _ 19 rfl rfl) q29 :)
                                                             exact Classical.byContradiction q71)
  have g : z.stroke 4 ◃ z.berth (p := p) s a ≤ z.ballast e ◃ z.berth s a :=
    (z.stroke_anti (show (1:ℕˢ) ≤ 4 by norm_num) _).trans
      (z.stroke_one_ballast hp hs a (by (set_option backward.isDefEq.respectTransparency false in
                                         rename_i qi1 _
                                         let q2 := z.toParams
                                         let q3 := load q2 (hnatCast e)
                                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                         let q7 := q2.toSettings
                                         let q8 : (Hy ℝ) := hintCast (hnatCast e) / hnatCast q7.n
                                         have q9 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q3 - 0) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h =>
                                           Tropic.Step.zero q6) }) 0 (q3 - 0) 7 rfl rfl
                                         have q10 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q3 - 0) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h =>
                                           Tropic.Step.zero q6) }) 3 (Tropic.Step.zero q6) 7 rfl rfl
                                         have q11 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q3 - 0) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h =>
                                           Tropic.Step.zero q6) }) 2 q8 7 rfl rfl
                                         have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q6 q8 (Tropic.Step.zero q6))
                                         have q13 := Tropic.Lin.ofZero _ _ false q8 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                         have q18 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q7.u) q7.bar (Tropic.Step.one q6)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q7))
                                         have q19 := Tropic.Step.cmp_link q6 (Scale.v q7.r) q7.bar (Tropic.Step.one q6) (@And.right _ _ (@Settings.on_r q7)) (Tropic.Step.cmp_z _ _ _ _ q18)
                                         have q22 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q3 - 0) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h =>
                                           Tropic.Step.zero q6) }) 1 (Tropic.Step.one q6) 7 rfl rfl
                                         have q23 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q7.G) (Tropic.Step.one q6) (q3 - 0)) (@Iff.refl _) ml
                                         have q24 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q3 - 0) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h => Tropic.Step.zero q6) })
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                                         have q26 := fun (q1 : ¬Scale.Mod (buoy q2) q3) => have q16 := (fun (q4 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q8 (q3 - 0)) => have q14 := (Tropic.Lin.plus q6
                                           ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q3 - 0) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h => Tropic.Step.zero q6) }) false q8 (Tropic.Pack.spot
                                           (Nat.pow 7 3)) (Tropic.Lin.ofGood _ _ false q8 false _ _ q10 rfl) (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q9 q4) :); (Tropic.Lin.finish _ _ _ _ false _
                                           (@Tropic.spot_intro q6 _ 2 q8 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q13 _ q14) 0 (@Tropic.checked q6 _ _ 7 rfl rfl) (@Tropic.Step.cmp_z q6 _ q8 _ q1) :) :);
                                           have q17 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) (@Tropic.Step.cmp_z q6 _ q8 _ q1) :); have q20 := (Tropic.Mag.strong _ _ (Scale.v q7.G) _ _ _
                                           (@Tropic.spot_intro q6 _ 1 _ 7 rfl rfl) _ _ q11 q1 q19 :); have q21 := (Tropic.Mag.plus _ _ _ _ q20 _ (@Tropic.Mag.weak q6 _ _ _ q8 _ q11 _ _ q9 (Classical.byContradiction q16)
                                           (@Tropic.Step.cmp_z q6 _ q8 _ q1) (@Tropic.Mag.twoMark q6 _)) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q22 q23 q17 _ q21 q24 :); (Tropic.Mag.finish _ _ q25 :)
                                         exact Classical.byContradiction q26)))
  have m := z.model_hull hp hs ha
  have d := m.leak m.marks_top m.le le_rfl (z.marks_power hp hs ha e)
    (by rw [wake_eq]; exact le_sup_left)
  rw [wake,sup_of_le_right g,bowtop,Wind.vol,← z.debt_eq (z.ballast_le_nat ..)] at d
  have := d.trans (z.debt_ballast hp hs (by (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1 _
                                             let q2 := z.toSettings
                                             let q3 := q2.G
                                             let q4 := load z.toParams (hnatCast e)
                                             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                             let q7 := q2.bar
                                             let q8 := Tropic.Step.one q6
                                             have q9 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q7 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                             have q10 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q7 q8 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                             let q12 : (Hy ℝ) := hintCast (hnatCast e) / hnatCast q2.n
                                             have q13 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q12) (Tropic.fork q6 2 (fun h => q4 - 0) fun h => Tropic.Step.zero q6) }) 2
                                               (q4 - 0) 7 rfl rfl
                                             have q14 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q12) (Tropic.fork q6 2 (fun h => q4 - 0) fun h => Tropic.Step.zero q6) }) 3
                                               (Tropic.Step.zero q6) 7 rfl rfl
                                             have q15 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q12) (Tropic.fork q6 2 (fun h => q4 - 0) fun h =>
                                               Tropic.Step.zero q6) }) 1 q12 7 rfl rfl
                                             have q16 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 (Tropic.Op.subRow q6 q12 (Tropic.Step.zero q6))
                                             have q17 := Tropic.Lin.ofZero _ _ false q12 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                             have q18 := Tropic.Lin.ofGood _ _ false q12 false _ _ q14 rfl
                                             have q23 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q12) (Tropic.fork q6 2 (fun h => q4 - 0) fun h =>
                                               Tropic.Step.zero q6) }) 0 q8 7 rfl rfl
                                             have q24 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3) q8 (q4 - 0)) (@Iff.refl _) ml
                                             have q27 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q12) (Tropic.fork q6 2 (fun h => q4 - 0) fun h => Tropic.Step.zero q6) })
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                             have q29 := fun (q1 : ¬Scale.Mod q3 q4) => have q21 := (fun (q11 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q12 (q4 - 0)) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) q18
                                               (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q11) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q6 _ 1 q12 7 rfl rfl) _
                                               (Tropic.Lin.plus _ _ _ _ _ q17 _ q19) 0 (@Tropic.checked q6 _ _ 7 rfl rfl) (@Tropic.Step.cmp_z q6 _ q12 q8 q1) :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21)
                                               (@Tropic.Step.cmp_z q6 _ q12 q8 q1) :); have q25 := (Tropic.Mag.strong _ _ (Scale.v q3) _ _ _ q13 _ _ q23 q24 q22 :); have q26 := (Tropic.Mag.plus _ _ _ _ q25 _
                                               (@Tropic.Mag.weak q6 _ _ _ q12 _ q15 _ _ q13 (Classical.byContradiction q21) (@Tropic.Step.cmp_z q6 _ q12 q8 q1) (@Tropic.Mag.twoMark q6 _)) :);
                                               have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ q15 q1 q10 _ q26 q27 :); (Tropic.Mag.finish _ _ q28 :)
                                             exact Classical.byContradiction q29)) a)
  exact top_unique (HX.Obj.Sub.leak_eq_zero.mp (by rw [← div_left_inj' z.unit_pos.ne',zero_div]; (set_option backward.isDefEq.respectTransparency false in
                                                                                                  rename_i qi1 qi2
                                                                                                  let q2 := z.toParams
                                                                                                  let q3 := q2.toSettings
                                                                                                  let q4 := Hom.range (rowPower z s p a e)
                                                                                                  let q5 := Chassis.unit z.toChassis
                                                                                                  let q6 := Obj.Sub.leak ⊤ q4 / q5
                                                                                                  have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                  let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                                                                  let q10 := HB.a (Slot.I s)
                                                                                                  let q11 := Slot.mu s / Slot.b s
                                                                                                  let q12 := fare q2 p (hnatCast e)
                                                                                                  let q13 := Tropic.Step.one q9
                                                                                                  let q14 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q6) (@Scale.R.val q3.G 0)
                                                                                                  let q15 := hintCast (hnatCast e) * HPrime.log p / hnatCast q3.n
                                                                                                  let q16 := q12 * Slot.nu s
                                                                                                  let q17 := slotCap q2
                                                                                                  let q18 := HB.ell (Slot.I s)
                                                                                                  let q19 := Slot.t s * Slot.ell s
                                                                                                  let q20 := (Slot.a s)⁻¹
                                                                                                  let q21 := Scale.R.val (Obj.Sub.leak ⊤ q4) / Scale.R.val q5
                                                                                                  let q22 := floorWide q2
                                                                                                  let q23 := Scale.v (Params.d q2)
                                                                                                  let q24 := q3.bar
                                                                                                  let q25 := Scale.v q3.h
                                                                                                  let q26 := Scale.v q3.G
                                                                                                  let q27 := Tropic.Step.zero q9
                                                                                                  let q28 : (Tropic.Basis q9) := { base := 35, env := Tropic.fork q9 16 (Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0
                                                                                                                                     (fun h => Tropic.Op.sub q9 (HB.b (Slot.I s)) q10) fun h => q10) (Tropic.fork q9 2 (fun h => HB.b
                                                                                                                                     (Slot.I s)) fun h => Tropic.Op.sub q9 q11 (Slot.nu s))) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h =>
                                                                                                                                     Slot.nu s) fun h => q11) (Tropic.fork q9 6 (fun h => Tropic.Op.sub q9 (Slot.nu s) (Slot.mu s / Slot.a s))
                                                                                                                                     fun h => Slot.mu s / Slot.a s))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q12 - 0)
                                                                                                                                     fun h => q13) (Tropic.fork q9 10 (fun h => q14) fun h => q15)) (Tropic.fork q9 13 (Tropic.fork q9 12
                                                                                                                                     (fun h => q16) fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 14 (fun h => q17) (Tropic.fork q9 15
                                                                                                                                     (fun h => Slot.t s) fun h => q18))))) (Tropic.fork q9 24 (Tropic.fork q9 20 (Tropic.fork q9 18
                                                                                                    (Tropic.fork q9 17 (fun h => q19) fun h => q20) (Tropic.fork q9 19 (fun h => q21) fun h => q22)) (Tropic.fork q9 22 (Tropic.fork q9 21
                                                                                                    (fun h => Tropic.Step.cost q9 q22) fun h => q23) (Tropic.fork q9 23 (fun h => Tropic.Step.cost q9 q23) fun h => q24))) (Tropic.fork q9 28
                                                                                                    (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h => q25) fun h => Tropic.Step.cost q9 q25) (Tropic.fork q9 27 (fun h => q26) fun h =>
                                                                                                    Tropic.Step.cost q9 q26)) (Tropic.fork q9 30 (Tropic.fork q9 29 (fun h => q27) fun h => Scale.R.val (Obj.Sub.leak ⊤ q4 / q5) - q16)
                                                                                                    (Tropic.fork q9 31 (fun h => Tropic.Op.sub q9 q13 q18) (Tropic.fork q9 32 (fun h => Tropic.Op.sub q9 (Slot.t s) q17) fun h =>
                                                                                                    Tropic.Op.sub q9 q20 q17))))) }
                                                                                                  have q29 := Tropic.spot_intro q9 q28 0 (Tropic.Op.sub q9 (HB.b (Slot.I s)) q10) 35 rfl rfl
                                                                                                  have q30 := Tropic.spot_intro q9 q28 2 (HB.b (Slot.I s)) 35 rfl rfl
                                                                                                  have q31 := Tropic.Lin.radd _ _ _ _ q29 _ _ (Tropic.spot_intro q9 q28 1 q10 35 rfl rfl) _ _ q30 (Tropic.Op.subRow q9 (HB.b (Slot.I s)) q10)
                                                                                                  have q32 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzNeg _ _ _ q31)
                                                                                                  have q35 := fun (q33 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 (HB.b (Slot.I s)) q10)) => Iff.mp (Tropic.Op.ltNot q9 q10 (HB.b
                                                                                                    (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q9 _ q10) (@Tropic.Step.sign_cover q9 _ q33))
                                                                                                  have q36 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q29 (Classical.byContradiction q35)
                                                                                                  have q39 := fun (q7 : ¬Tropic.Promo q9 true q10 (HB.b (Slot.I s))) => have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 35 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q30 q7) (Tropic.Pack.spot (Nat.pow 35 0)) q36 :);
                                                                                                    (Tropic.Lin.finish q9 q28 true q10 true (Tropic.Pack.spot (Nat.pow 35 1)) (@Tropic.spot_intro q9 _ 1 q10 35 rfl rfl) (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1)))
                                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))
                                                                                                       (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q37) 0 (@Tropic.checked q9 q28 _ 35 rfl rfl) (@Iff.mp _ _
                                                                                                    (@Tropic.Op.ltNot q9 q27 q10) (@HB.a_pos _)) :)
                                                                                                  have q43 := fun (q41 : Tropic.Good q9 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q9 true true (Slot.t s))
                                                                                                    (Tropic.Op.ltNot q9 q27 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q9 (Slot.t s) true q41)
                                                                                                  have q46 := fun (q44 : Tropic.Good q9 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q9 true true q18) (Tropic.Op.ltNot q9 q27 q18)
                                                                                                    (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q9 q18 true q44)
                                                                                                  have q47 := Tropic.Step.prod_nz q9 (Slot.t s) q18 q19 rfl q43 q46
                                                                                                  let q49 := Tropic.Op.inv q9 (HB.b (Slot.I s))
                                                                                                  have q50 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q39)
                                                                                                  have q55 := fun (q51 : Tropic.Good q9 false false q10) => have q52 := (Iff.mpr (Tropic.Step.inv_good q9 q10 q20 rfl false false) q51 :);
                                                                                                    have q53 := (Iff.mp (Tropic.Step.inv_good q9 q10 q20 rfl true true) (Tropic.Step.of_zero q9 q20 true q52) :);
                                                                                                    (@Iff.mp (0 < q10) (¬Tropic.Good q9 true true q10) (Tropic.Op.ltNot q9 q27 q10) (HB.a_pos (Slot.I s)) q53 :)
                                                                                                  let q56 := Tropic.Step.two q9
                                                                                                  have q58 := fun (q48 : Tropic.Good q9 false false q49) => Tropic.Step.cmp_link _ q56 _ _ q50 q55 (@Iff.mp _ _
                                                                                                    (@Tropic.Step.inv_good q9 _ q49 rfl _ _) q48)
                                                                                                  have q61 := fun (q59 : ¬Tropic.Good q9 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q9 true true (Slot.t s))
                                                                                                    (Tropic.Op.ltNot q9 q27 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q59)
                                                                                                  have q64 := fun (q62 : ¬Tropic.Good q9 true false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q9 true true q18) (Tropic.Op.ltNot q9 q27 q18)
                                                                                                    (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q62)
                                                                                                  have q65 := Tropic.Step.prod_sign q9 (Slot.t s) q18 q19 rfl false false (Classical.byContradiction q61) (Classical.byContradiction q64)
                                                                                                  have q68 := Tropic.spot_intro q9 q28 4 (Slot.nu s) 35 rfl rfl
                                                                                                  have q71 := Tropic.spot_intro q9 q28 7 (Slot.mu s / Slot.a s) 35 rfl rfl
                                                                                                  have q74 := Tropic.Lin.ofZero _ _ false q15 _ (@Tropic.Lin.rzNeg q9 q28 _ (@Tropic.Lin.radd q9 q28 _ _
                                                                                                    (@Tropic.spot_intro q9 q28 8 _ 35 rfl rfl) q27 _ (@Tropic.spot_intro q9 q28 29 q27 35 rfl rfl) q15 _
                                                                                                    (Tropic.spot_intro q9 q28 11 q15 35 rfl rfl) (@Tropic.Op.subRow q9 q15 q27)))
                                                                                                  have q75 := Tropic.Lin.ofGood _ _ false q15 false _ _ (Tropic.spot_intro q9 q28 29 q27 35 rfl rfl) rfl
                                                                                                  have q80 := Tropic.Lin.ofZero _ _ false q21 _ (@Tropic.Lin.rzNeg q9 q28 _ (@Tropic.Lin.radd q9 q28 _ _
                                                                                                    (@Tropic.spot_intro q9 q28 30 _ 35 rfl rfl) q16 _ (@Tropic.spot_intro q9 q28 12 q16 35 rfl rfl) q21 _
                                                                                                    (Tropic.spot_intro q9 q28 19 q21 35 rfl rfl) (@Tropic.Op.subRow q9 q21 q16)))
                                                                                                  let q88 := Scale.v q3.u
                                                                                                  have q89 := @Iff.mp _ (¬Tropic.Cmp q9 q88 q24 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                                  let q90 := Scale.v q3.r
                                                                                                  have q91 := Tropic.Step.cmp_link q9 q90 q24 q13 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q89)
                                                                                                  have q94 := Tropic.Lin.ofGood _ _ false q14 true _ _ (Tropic.spot_intro q9 q28 29 q27 35 rfl rfl) rfl
                                                                                                  let q115 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q26 q17) q22) q23) q90) q25
                                                                                                  have q116 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q9 q115)
                                                                                                  have q117 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q116)
                                                                                                  have q118 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q117)
                                                                                                  have q122 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q117)
                                                                                                  have q123 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q28 13 _ 35 rfl rfl) q122
                                                                                                  have q124 := @Iff.mp _ (¬Tropic.Cmp q9 q88 q17 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                                                                  have q125 := Tropic.Mag.weak _ _ _ q56 _ _ (Tropic.spot_intro q9 q28 14 q17 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q28 13 _ 35 rfl rfl)
                                                                                                    (Tropic.Step.cost_lb q9 q17) (Tropic.Step.cmp_z _ _ _ _ q124) (Tropic.Mag.twoMark q9 q115)
                                                                                                  have q126 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q123 2) _ (Tropic.Mag.times _ _ _ _ q125 2)
                                                                                                  have q129 := fun (q127 : Tropic.Good q9 false false q20) => @Iff.mp (0 < q10) (¬Tropic.Good q9 true true q10) (Tropic.Op.ltNot q9 q27 q10)
                                                                                                    (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good q9 q10 q20 rfl true true) (@Tropic.Step.of_zero q9 q20 _ q127))
                                                                                                  have q130 := Tropic.Step.prod_nz q9 q19 q20 (Slot.mu s / Slot.a s) (Tropic.Op.divRow q9 q19 q10) q47 q129
                                                                                                  have q131 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q28 17 q19 35 rfl rfl) _ _ (Tropic.spot_intro q9 q28 18 q20 35 rfl rfl) _ _ q71
                                                                                                    (Tropic.Op.divRow q9 q19 q10) q130
                                                                                                  have q132 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q28 q115 _ (@Tropic.Mag.ofMul q9 q28 _ _
                                                                                                    (@Tropic.spot_intro q9 q28 15 _ 35 rfl rfl) q18 _ (@Tropic.spot_intro q9 q28 16 q18 35 rfl rfl) q19 _
                                                                                                    (@Tropic.spot_intro q9 q28 17 q19 35 rfl rfl) rfl q47)) _ (Tropic.Mag.ofUnit _ _ q115 _ q131)
                                                                                                  have q135 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q9 q28 _ (@Tropic.Lin.radd q9 q28 _ _
                                                                                                    (@Tropic.spot_intro q9 q28 31 _ 35 rfl rfl) q18 _ (Tropic.spot_intro q9 q28 16 q18 35 rfl rfl) q13 _
                                                                                                    (Tropic.spot_intro q9 q28 9 q13 35 rfl rfl) (@Tropic.Op.subRow q9 q13 q18)))
                                                                                                  have q139 := fun (q137 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q13 q18)) => @Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q9 q18 q13)
                                                                                                    (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q13 q18) (@Tropic.Step.sign_cover q9 _ q137))
                                                                                                  have q140 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q9 q28 31 _ 35 rfl rfl) (Classical.byContradiction q139)
                                                                                                  have q143 := fun (q134 : ¬Tropic.Cmp q9 q56 q18 q13) => have q136 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                    (Tropic.spot_intro q9 q28 9 q13 35 rfl rfl) q134 :); have q141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 35 9))) q136 (Tropic.Pack.spot (Nat.pow 35 31)) q140 :);
                                                                                                    (Tropic.Lin.finish q9 q28 true q18 true (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.spot_intro q9 q28 16 q18 35 rfl rfl) (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 31)) (Tropic.Pack.spot (Nat.pow 35 16)))
                                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))
                                                                                                       (Tropic.Pack.spot (Nat.pow 35 31)))) (Tropic.Lin.plus _ _ _ _ _ q135 _ q141) 0 (@Tropic.checked q9 q28 _ 35 rfl rfl) (@Iff.mp _ _
                                                                                                    (Tropic.Op.ltNot q9 q27 q18) (HB.ell_pos (Slot.I s))) :)
                                                                                                  have q144 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q28 16 q18 35 rfl rfl) _ _ (Tropic.spot_intro q9 q28 9 q13 35 rfl rfl)
                                                                                                    (Classical.byContradiction q143) q46 (Tropic.Mag.twoMark q9 q115)
                                                                                                  have q147 := Tropic.spot_intro q9 q28 15 (Slot.t s) 35 rfl rfl
                                                                                                  have q150 := Tropic.spot_intro q9 q28 32 (Tropic.Op.sub q9 (Slot.t s) q17) 35 rfl rfl
                                                                                                  have q151 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Slot.t s) q17)) (Tropic.Op.leSub q9 (Slot.t s) q17) (@And.right _ _
                                                                                                    (@And.right _ _ hs))
                                                                                                  have q152 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q150 q151
                                                                                                  have q156 := fun (q148 : ¬Tropic.Cmp q9 q56 (Slot.t s) q17) => have q149 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                    (Tropic.spot_intro q9 q28 14 q17 35 rfl rfl) q148 :); have q153 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 35 14))) q149 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 32))) q152 :); have q154 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                    (@Tropic.Lin.ofZero q9 q28 _ _ _ (@Tropic.Lin.radd q9 q28 _ _ (@Tropic.spot_intro q9 q28 32 _ 35 rfl rfl) q17 _
                                                                                                    (Tropic.spot_intro q9 q28 14 q17 35 rfl rfl) _ _ q147 (@Tropic.Op.subRow q9 _ q17))) _ q153 :);
                                                                                                    (Tropic.Lin.finish q9 q28 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 35 15)) q147 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.spot (Nat.pow 35 32)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))))
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 32))))) q154 0
                                                                                                       (@Tropic.checked q9 q28 _ 35 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 q27 (Slot.t s)) (Slot.t_pos s)) :)
                                                                                                  have q157 := Tropic.Mag.weak _ _ _ _ _ _ q147 _ _ (Tropic.spot_intro q9 q28 14 q17 35 rfl rfl) (Classical.byContradiction q156) q43
                                                                                                    (Tropic.Mag.twoMark q9 q115)
                                                                                                  have q165 := Tropic.spot_intro q9 q28 33 (Tropic.Op.sub q9 q20 q17) 35 rfl rfl
                                                                                                  have q166 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q20 q17)) (Tropic.Op.leSub q9 q20 q17) (@And.left _ _ (@And.right _ _ hs))
                                                                                                  have q171 := fun (q169 : Tropic.Good q9 true true q20) => @Iff.mp (0 < q10) (¬Tropic.Good q9 true true q10) (Tropic.Op.ltNot q9 q27 q10)
                                                                                                    (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good q9 q10 q20 rfl true true) q169)
                                                                                                  have q173 := fun (q163 : ¬Tropic.Promo q9 true q20 q17) => have q164 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                    (Tropic.spot_intro q9 q28 14 q17 35 rfl rfl) q163 :); have q167 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 35 14))) q164 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 33))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q165 q166) :);
                                                                                                    have q168 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q28 _ q20 _ (@Tropic.Lin.radd q9 q28 _ _
                                                                                                    (@Tropic.spot_intro q9 q28 33 _ 35 rfl rfl) q17 _ (Tropic.spot_intro q9 q28 14 q17 35 rfl rfl) q20 _
                                                                                                    (Tropic.spot_intro q9 q28 18 q20 35 rfl rfl) (@Tropic.Op.subRow q9 q20 q17))) _ q167 :);
                                                                                                    (Tropic.Lin.finish q9 q28 true q20 true (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.spot_intro q9 q28 18 q20 35 rfl rfl) (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 33)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap
                                                                                                       (Tropic.Pack.spot (Nat.pow 35 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap
                                                                                                       (Tropic.Pack.spot (Nat.pow 35 33))))) q168 0 (@Tropic.checked q9 q28 _ 35 rfl rfl) q171 :)
                                                                                                  have q174 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q173)
                                                                                                  have q175 := Tropic.Mag.weak _ _ _ q56 _ _ (Tropic.spot_intro q9 q28 18 q20 35 rfl rfl) _ _
                                                                                                    (Tropic.spot_intro q9 q28 14 q17 35 rfl rfl) q174 q129 (Tropic.Mag.twoMark q9 q115)
                                                                                                  have q179 := @Iff.mp _ (¬Tropic.Cmp q9 q17 q22 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                                                                  have q180 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q28 9 q13 35 rfl rfl)
                                                                                                  have q181 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q28 21 _ 35 rfl rfl) (@Tropic.Mag.rightMark q9 q115 _ q22 q117)
                                                                                                  have q182 := @Iff.mp _ (¬Tropic.Cmp q9 q88 q22 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                                                                  have q183 := Tropic.Mag.weak _ _ _ q56 _ _ (Tropic.spot_intro q9 q28 20 q22 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q28 21 _ 35 rfl rfl)
                                                                                                    (Tropic.Step.cost_lb q9 q22) (Tropic.Step.cmp_z _ _ _ _ q182) (Tropic.Mag.twoMark q9 q115)
                                                                                                  have q184 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q115 _ q180) _ (Tropic.Mag.plus _ _ _ _ q181 _ q183)
                                                                                                  have q185 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q28 9 q13 35 rfl rfl) _ _
                                                                                                    (Tropic.spot_intro q9 q28 20 q22 35 rfl rfl) q179 q91 _ q184 (@Tropic.checked q9 q28 _ 35 rfl rfl)
                                                                                                  have q186 := @Iff.mp _ (¬Tropic.Cmp q9 q22 q23 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                                                                  have q187 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q115 _ q180) _ (@Tropic.Mag.plus q9 q28 q115 _
                                                                                                    (@Tropic.Mag.marked q9 q28 q115 q23 _ (@Tropic.spot_intro q9 q28 23 _ 35 rfl rfl) (@Tropic.Mag.rightMark q9 q115 _ q23
                                                                                                    (Tropic.Mag.leftMark _ _ _ _ q116))) _ (@Tropic.Mag.weak q9 q28 q115 q56 q23 _ (Tropic.spot_intro q9 q28 22 q23 35 rfl rfl) _ _
                                                                                                    (@Tropic.spot_intro q9 q28 23 _ 35 rfl rfl) (@Tropic.Step.cost_lb q9 q23) (@Tropic.Step.cmp_z q9 q22 q23 q13 q186)
                                                                                                    (Tropic.Mag.twoMark q9 q115)))
                                                                                                  have q188 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q28 9 q13 35 rfl rfl) _ _
                                                                                                    (Tropic.spot_intro q9 q28 22 q23 35 rfl rfl) q186 q91 _ q187 (@Tropic.checked q9 q28 _ 35 rfl rfl)
                                                                                                  have q190 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q28 24 q24 35 rfl rfl) _ _ (Tropic.spot_intro q9 q28 9 q13 35 rfl rfl)
                                                                                                    (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q89) (@Tropic.Mag.rightMark q9 q115 _ q90 q116)
                                                                                                  have q191 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q28 9 q13 35 rfl rfl) _ _ (Tropic.spot_intro q9 q28 24 q24 35 rfl rfl)
                                                                                                    (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d q2))) q91 _ q190 (@Tropic.checked q9 q28 _ 35 rfl rfl)
                                                                                                  have q192 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                                  have q193 := @Iff.mp _ (¬Tropic.Cmp q9 q90 q25 q13) (@Iff.refl _) (And.left (And.right q192))
                                                                                                  have q194 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q115 _ q180) _ (@Tropic.Mag.plus q9 q28 q115 _
                                                                                                    (@Tropic.Mag.marked q9 q28 q115 q25 _ (@Tropic.spot_intro q9 q28 26 _ 35 rfl rfl) (@Tropic.Mag.rightMark q9 q115 _ q25
                                                                                                    (Tropic.Mag.rootMark q9 q115))) _ (@Tropic.Mag.weak q9 q28 q115 q56 q25 _ (Tropic.spot_intro q9 q28 25 q25 35 rfl rfl) _ _
                                                                                                    (@Tropic.spot_intro q9 q28 26 _ 35 rfl rfl) (@Tropic.Step.cost_lb q9 q25) (@Tropic.Step.cmp_z q9 q90 q25 q13 q193)
                                                                                                    (Tropic.Mag.twoMark q9 q115)))
                                                                                                  have q195 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q28 9 q13 35 rfl rfl) _ _
                                                                                                    (Tropic.spot_intro q9 q28 25 q25 35 rfl rfl) q193 q91 _ q194 (@Tropic.checked q9 q28 _ 35 rfl rfl)
                                                                                                  have q197 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q28 28 _ 35 rfl rfl) q118
                                                                                                  have q198 := @Iff.mp _ (¬Tropic.Cmp q9 q25 q26 q13) (@Iff.refl _) (@And.right _ _ (And.right q192))
                                                                                                  have q199 := Tropic.Mag.weak _ _ _ q56 _ _ (Tropic.spot_intro q9 q28 27 q26 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q28 28 _ 35 rfl rfl)
                                                                                                    (Tropic.Step.cost_lb q9 q26) (Tropic.Step.cmp_z _ _ _ _ q198) (Tropic.Mag.twoMark q9 q115)
                                                                                                  have q200 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q115 _ q180) _ (Tropic.Mag.plus _ _ _ _ q197 _ q199)
                                                                                                  have q201 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q28 9 q13 35 rfl rfl) _ _ (Tropic.spot_intro q9 q28 27 q26 35 rfl rfl)
                                                                                                    (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q192))) q91 _ q200 (@Tropic.checked q9 q28 _ 35 rfl rfl)
                                                                                                  have q204 := Tropic.spot_intro q9 q28 6 (Tropic.Op.sub q9 (Slot.nu s) (Slot.mu s / Slot.a s)) 35 rfl rfl
                                                                                                  have q205 := Tropic.Op.leSub q9 (Slot.nu s) (Slot.mu s / Slot.a s)
                                                                                                  have q206 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Slot.nu s) (Slot.mu s / Slot.a s))) q205 (And.right (Slot.nu_bounds s))
                                                                                                  have q207 := Tropic.Lin.ofGood _ _ _ (Slot.nu s) _ _ _ q204 q206
                                                                                                  have q214 := Tropic.spot_intro q9 q28 3 (Tropic.Op.sub q9 q11 (Slot.nu s)) 35 rfl rfl
                                                                                                  have q215 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q11 (Slot.nu s))) (Tropic.Op.leSub q9 q11 (Slot.nu s)) (And.left
                                                                                                    (Slot.nu_bounds s))
                                                                                                  have q224 := fun (q1 : ¬q6 = 0) => have q84 := (fun (q83 : Tropic.Good q9 false false q21) => q1 (@Iff.mpr _ _ (@RTrop.eq _ q6 _) q83) :);
                                                                                                    have q87 := (fun (q85 : ¬Tropic.Cmp q9 q26 q13 q14) => @Iff.mp _ (¬¬Grow q26 1 q14) (@Iff.refl _) (@Tropic.Op.impApp _ _
                                                                                                    (@Scale.R.gap _ q6 _) (@Iff.mpr _ _ (@Iff.refl _) q84)) (@Iff.mpr _ _ (@Iff.refl _) q85) :); have q92 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                    (Tropic.spot_intro q9 q28 9 q13 35 rfl rfl) _ _ (Tropic.spot_intro q9 q28 10 q14 35 rfl rfl) (Classical.byContradiction q87) q91
                                                                                                    (Tropic.Mag.rootMark q9 q26) :); have q98 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q87) q91 :); have q100 := (fun
                                                                                                    (q93 : ¬Tropic.Cmp q9 q56 q14 q21) => have q95 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                                    (Tropic.spot_intro q9 q28 19 q21 35 rfl rfl) q93 :); have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 35 29))) q94 (Tropic.Pack.spot (Nat.pow 35 19)) q95 :); have q97 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q28 _ q14 _
                                                                                                    (@Tropic.Lin.radd q9 q28 q14 _ (Tropic.spot_intro q9 q28 10 q14 35 rfl rfl) q27 _ (Tropic.spot_intro q9 q28 29 q27 35 rfl rfl) q21 _
                                                                                                    (Tropic.spot_intro q9 q28 19 q21 35 rfl rfl) (@Tropic.Op.subRow q9 q21 q27))) _ q96 :); (Tropic.Lin.finish q9 q28 false q14 false
                                                                                                    (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.spot_intro q9 q28 10 q14 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))))
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29))) (Tropic.Pack.spot (Nat.pow 35 19)))) q97 0
                                                                                                    (@Tropic.checked q9 q28 _ 35 rfl rfl) q98 :) :); have q101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q28 10 q14 35 rfl rfl) _ _
                                                                                                    (Tropic.spot_intro q9 q28 19 q21 35 rfl rfl) (Classical.byContradiction q100) q98 (Tropic.Mag.twoMark q9 q26) :); have q104 := (fun
                                                                                                    (q82 : Tropic.Cmp q9 q56 q21 (Scale.R.val (Obj.Sub.leak ⊤ q4 / q5) - q16)) => have q102 := (Tropic.Mag.plus _ _ _ _
                                                                                                    (@Tropic.Mag.weak q9 q28 q26 q56 q21 _ (Tropic.spot_intro q9 q28 19 q21 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q28 30 _ 35 rfl rfl) q82 q84
                                                                                                    (@Tropic.Mag.twoMark q9 q26)) _ q101 :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 q28 30 _ 35 rfl rfl) _ _
                                                                                                    (Tropic.spot_intro q9 q28 9 q13 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) this) (Tropic.Step.cmp_link _ _ _ _ q82 q84) _
                                                                                                    (Tropic.Mag.plus _ _ _ _ q92 _ q102) (@Tropic.checked q9 q28 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q103 :) :);
                                                                                                    have q105 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q9 q28 30 _ 35 rfl rfl) q104 :); have q108 := (fun
                                                                                                    (q79 : ¬Tropic.Cmp q9 q56 q21 q16) => have q81 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                                    (Tropic.spot_intro q9 q28 12 q16 35 rfl rfl) q79 :); have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 12)) q81
                                                                                                    (Tropic.Pack.spot (Nat.pow 35 30)) q105 :); (Tropic.Lin.finish q9 q28 false q21 false (Tropic.Pack.spot (Nat.pow 35 19))
                                                                                                    (Tropic.spot_intro q9 q28 19 q21 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                    (Nat.pow 35 30)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))))) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 30)))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q106) 0
                                                                                                    (@Tropic.checked q9 q28 _ 35 rfl rfl) q84 :) :); have q111 := (fun (q78 : Tropic.Good q9 false false q15) =>
                                                                                                    have q109 := (Tropic.Step.prod_left q9 q15 (Slot.nu s) q16 rfl q78 :); (Tropic.Step.cmp_link _ _ _ _
                                                                                                    (Classical.byContradiction q108) q84 q109 :) :); have q113 := (fun (q73 : ¬Tropic.Cmp q9 q56 q15 (q12 - 0)) =>
                                                                                                    have q76 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q9 q28 8 _ 35 rfl rfl) q73 :);
                                                                                                    have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 29)) q75 (Tropic.Pack.spot (Nat.pow 35 8)) q76 :);
                                                                                                    (Tropic.Lin.finish q9 q28 false q15 false (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.spot_intro q9 q28 11 q15 35 rfl rfl) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 29)))
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 29)) (Tropic.Pack.spot
                                                                                                    (Nat.pow 35 8)))) (Tropic.Lin.plus _ _ _ _ _ q74 _ q77) 0 (@Tropic.checked q9 q28 _ 35 rfl rfl) q111 :) :);
                                                                                                    have q114 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) q111 :); have q119 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                    (Tropic.spot_intro q9 q28 9 q13 35 rfl rfl) _ _ (Tropic.spot_intro q9 q28 10 q14 35 rfl rfl) (Classical.byContradiction q87) q91 q118 :);
                                                                                                    have q120 := (Tropic.Mag.plus _ _ _ _ q119 _ (@Tropic.Mag.ofUnit q9 q28 q115 _ (@Tropic.Mag.ofMul q9 q28 q15 _
                                                                                                    (Tropic.spot_intro q9 q28 11 q15 35 rfl rfl) _ _ q68 q16 _ (Tropic.spot_intro q9 q28 12 q16 35 rfl rfl) rfl
                                                                                                    (@Tropic.Step.cmp_link q9 q56 q21 q16 (Classical.byContradiction q108) q84))) :); have q121 := (Tropic.Mag.plus _ _ _ _
                                                                                                    (@Tropic.Mag.ofUnit q9 q28 _ _ (@Tropic.Mag.negUnit q9 q28 _ (@Tropic.Mag.ofOne q9 q28 _
                                                                                                    (Tropic.spot_intro q9 q28 9 q13 35 rfl rfl)))) _ q120 :); have q133 := (Tropic.Mag.plus _ _ _ _ q121 _
                                                                                                    (Tropic.Mag.plus _ _ _ _ q126 _ q132) :); have q145 := (Tropic.Mag.plus _ _ _ _ q144 _ (@Tropic.Mag.plus q9 q28 q115 _
                                                                                                    (@Tropic.Mag.weak q9 q28 q115 q56 q21 _ (Tropic.spot_intro q9 q28 19 q21 35 rfl rfl) q16 _ (Tropic.spot_intro q9 q28 12 q16 35 rfl rfl)
                                                                                                    (Classical.byContradiction q108) q84 (Tropic.Mag.twoMark q9 q115)) _ (@Tropic.Mag.weak q9 q28 q115 q56 q15 _
                                                                                                    (Tropic.spot_intro q9 q28 11 q15 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q28 8 _ 35 rfl rfl) (Classical.byContradiction q113) q111
                                                                                                    (Tropic.Mag.twoMark q9 q115))) :); have q146 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q28 10 q14 35 rfl rfl) _ _
                                                                                                    (Tropic.spot_intro q9 q28 19 q21 35 rfl rfl) (Classical.byContradiction q100) q98 (Tropic.Mag.twoMark q9 q115) :); have q161 := (fun
                                                                                                    (q158 : Tropic.Good q9 false false (Slot.nu s)) => have q159 := (Tropic.Step.prod_right q9 q15 (Slot.nu s) q16 rfl q158 :);
                                                                                                    (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q84 q159 :) :); have q203 := (fun (q72 : Tropic.Cmp q9 q56 (Slot.nu s)
                                                                                                    (Slot.mu s / Slot.a s)) => have q162 := (Tropic.Mag.weak _ _ _ _ _ _ q68 _ _ q71 q72 q161 (Tropic.Mag.twoMark q9 q115) :);
                                                                                                    have q176 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q146 _ q157) _ (Tropic.Mag.plus _ _ _ _ q162 _ q175) :);
                                                                                                    have q177 := (Tropic.Mag.plus _ _ _ _ q133 _ (Tropic.Mag.plus _ _ _ _ q145 _ q176) :); have q178 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                    (@Tropic.spot_intro q9 q28 8 _ 35 rfl rfl) _ _ (Tropic.spot_intro q9 q28 9 q13 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) l) q114 _ q177
                                                                                                    (@Tropic.checked q9 q28 _ 35 rfl rfl) :); have q189 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q178 q185) q188 :);
                                                                                                    have q196 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q189 q191) q195 :); (Tropic.Mag.finish _ _
                                                                                                    (Tropic.Mag.joinOut _ _ _ _ q196 q201) :) :); have q208 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7)))
                                                                                                    (Tropic.Lin.ofSmall _ _ true _ true _ _ q71 q203) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) q207 :);
                                                                                                    have q209 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q28 _ _ _ (@Tropic.Lin.radd q9 q28 _ _
                                                                                                    (@Tropic.spot_intro q9 q28 6 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q28 7 _ 35 rfl rfl) _ _ q68 (@Tropic.Op.subRow q9 _ _))) _ q208 :);
                                                                                                    have q211 := (fun (q70 : ¬Tropic.Good q9 true true (Slot.nu s)) => Tropic.Lin.finish q9 q28 true (Slot.nu s) true (Tropic.Pack.spot
                                                                                                    (Nat.pow 35 4)) q68 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot
                                                                                                    (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) q209 0 (@Tropic.checked q9 q28 _ 35 rfl rfl) q70 :);
                                                                                                    have q213 := (fun (q69 : Tropic.Promo q9 true q11 (Slot.nu s)) => Tropic.Step.promo_sign _ _ _ _ q69 (Classical.byContradiction q211) :);
                                                                                                    have q216 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q68 q213)
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q214 q215) :);
                                                                                                    have q217 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q28 _ q11 _ (@Tropic.Lin.radd q9 q28 _ _
                                                                                                    (@Tropic.spot_intro q9 q28 3 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q28 4 _ 35 rfl rfl) q11 _ (Tropic.spot_intro q9 q28 5 q11 35 rfl rfl)
                                                                                                    (@Tropic.Op.subRow q9 q11 _))) _ q216 :); have q219 := (fun (q67 : ¬Tropic.Good q9 true true q11) => Tropic.Lin.finish q9 q28 true q11 true
                                                                                                    (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.spot_intro q9 q28 5 q11 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) q217 0
                                                                                                    (@Tropic.checked q9 q28 _ 35 rfl rfl) q67 :); have q222 := (fun (q40 : Tropic.Good q9 true false (HB.b (Slot.I s))) =>
                                                                                                    have q66 := (Tropic.Step.prod_sign q9 q19 q49 q11 (Tropic.Op.divRow q9 q19 (HB.b (Slot.I s))) false false q65 (@Iff.mpr _ _
                                                                                                    (@Tropic.Step.inv_good q9 _ q49 rfl _ _) q40) :); have q220 := (Tropic.Step.sign_zero _ _ q66 (Classical.byContradiction q219) :);
                                                                                                    (Tropic.Step.prod_nz _ q19 _ q11 (Tropic.Op.divRow q9 q19 (HB.b (Slot.I s))) q47 q58 q220 :) :);
                                                                                                    (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q39) (Tropic.Step.sign_cover _ _ q222) :)
                                                                                                  exact Classical.byContradiction q224)))

lemma rowPower_add (e f) : z.rowPower s p a (e+f) =
    (z.rowPower s p a e).comp (z.rowPower s p a f) := by
  refine (z.cruise_power hp hs ha _).eq
    ((z.cruise_power hp hs ha _).comp (z.cruise_power hp hs ha _)) ?_
  rw [← Wind.pen_mul,← ballast_add,
    show ((e+f : ℕˢ) : ℤˢ) = e + f by (suffices q0 : ∀ (e f : ℕ), Nat.cast (e + f) = HAdd.hAdd (α := ℤ) (Nat.cast e) (Nat.cast f) from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          have q11 := @instAddHy._proof_1 ℤ Int.instAdd (hnatCast e) (hnatCast f)
                                          have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 e q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ e _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt e) _ q6 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                            (fixed ℤ) _ (hnatCast e) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q12 :); have q21 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 f q4) =>
                                            have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ f _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat e f) _ q7 :);
                                            have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (e + f) _ (fun i => q2 i + q4 i) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
                                            (@hnatCast._proof_1 ℤ instNatCastInt (e + f)) _ q9 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ f _ q4 (@Transfer.Prog.models_empty q1) q5 :);
                                            have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt f) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast f) _ (fun i => Nat.cast
                                            (q4 i)) q13 q15 :); have q17 := (Transfer.tr_eq _ _ (hnatCast (e + f)) _ _ _ q10 (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q16) :); have q19 := (fun (q18 : ShelfModel.Sample) => q0 (q2 q18)
                                            (q4 q18) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q17 q19) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
                                          exact Transfer.doneClose _ _ q25); clear e f; intro e f); simp]

lemma rowPower_anti {e f : ℕˢ} (l : z.fare p e ≤ₐ[z.G.v] z.fare p f) :
    (z.rowPower s p a f).range ≤ (z.rowPower s p a e).range := by
  rcases le_total e f with g|g
  · exact (z.marks_power hp hs ha _).le (z.marks_power hp hs ha _)
      (z.wake_le (z.ballast_anti (by (suffices q0 : ∀ {x14 : ℕ}, ∀ {x15 : ℕ}, (@LE.le ℕ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE x14 x15) → @LE.le ℤ _ (Nat.cast x14) (Nat.cast x15) from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 e q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ e _ q2
                                           (@Transfer.Prog.models_empty q1) q3 :); have q21 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 f q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ f _ q4 q6 q5 :);
                                           have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q20 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) =>
                                           have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ e _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                                           have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt e) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast e) _ (fun i => Nat.cast
                                           (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ f _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage)
                                           (Rep.reidx q5 q9) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt f) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _
                                           (hnatCast f) _ (fun i => Nat.cast (q4 (q9.run i))) q13 q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :); have q19 := (Transfer.finish _ _ q17 (fun
                                           (q18 : ShelfModel.Sample) => q0 (q10 q18)) :); (Transfer.doneBase q9.stage _ q19 :) :); (Transfer.dischargeProof _ _ _ g _ q8 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                           (@Transfer.tr_std q1 Type ℕ) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
                                         exact Transfer.doneClose _ _ q25); clear e f l g; intro e f g); exact_mod_cast g) _))
  obtain ⟨d,rfl⟩ : ∃ d, e = f + d := by (suffices q0 : ∀ {x14 : ℕ}, ∀ {x15 : ℕ}, (@LE.le ℕ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE x14 x15) → ∃ d, x15 = x14 + d from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 f q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ f _ q2
                                              (@Transfer.Prog.models_empty q1) q3 :); have q24 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 e q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ e _ q4 q6 q5 :);
                                              have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q23 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) => have q19 := (fun
                                              (q11 : NSA.Obj.El (fixed ℕ)) (q12 : Reidx q9.stage) (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q12.stage q11 q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ f _ (fun i =>
                                              q2 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q9) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ q13 q15 q14 :);
                                              have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat f q11) _ q16 :); (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx (Rep.reidx q5 q9) q12) q17 :) :);
                                              have q20 := (@Transfer.tr_ex q9.stage (fixed ℕ) (fun i => ℕ) (fun d => e = f + d) (fun i d => q4 (q9.run i) = q2 (q9.run i) + d) (@Transfer.tr_std q9.stage Type ℕ) q19 :);
                                              have q22 := (Transfer.finish _ _ q20 (fun (q21 : ShelfModel.Sample) => q0 (q10 q21)) :); (Transfer.doneBase q9.stage _ q22 :) :); (Transfer.dischargeProof _ _ _ g _ q8 q23 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :)
                                            exact Transfer.doneClose _ _ q28); clear e f l g; intro f e g); exact Nat.exists_eq_add_of_le g
  rw [z.fare_add_nat] at l
  have k := z.tiny_power hp hs ha (e := d) (by (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 _
                                                let q2 := z.toParams
                                                let q3 := q2.toSettings
                                                let q4 := Scale.v q3.G
                                                let q5 := fare q2 p (hnatCast d)
                                                let q6 := q5 - 0
                                                have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                let q9 := hintCast (hnatCast d) * HPrime.log p / hnatCast q3.n
                                                let q10 := fare q2 p (hnatCast f)
                                                let q11 := Tropic.Step.one q8
                                                have q12 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q6) fun h => Tropic.Step.zero q8) (Tropic.fork q8 2 (fun h => q9) fun h =>
                                                                                      hintCast (hnatCast f) * HPrime.log p / hnatCast q3.n)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q10 + q5) fun h => q10 + q5 - q10) (Tropic.fork q8 6
                                                  (fun h => Tropic.Op.sub q8 (max (q10 + q5 - q10) 0) (q10 + q5 - q10)) (Tropic.fork q8 7 (fun h => max (q10 + q5 - q10) 0) fun h => q11))) }) 0 q6 13 rfl rfl
                                                have q13 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q6) fun h => Tropic.Step.zero q8) (Tropic.fork q8 2 (fun h => q9) fun h =>
                                                                                      hintCast (hnatCast f) * HPrime.log p / hnatCast q3.n)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q10 + q5) fun h => q10 + q5 - q10) (Tropic.fork q8 6
                                                  (fun h => Tropic.Op.sub q8 (max (q10 + q5 - q10) 0) (q10 + q5 - q10)) (Tropic.fork q8 7 (fun h => max (q10 + q5 - q10) 0) fun h => q11))) }) 1 (Tropic.Step.zero q8) 13 rfl rfl
                                                have q14 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q6) fun h => Tropic.Step.zero q8) (Tropic.fork q8 2 (fun h => q9) fun h =>
                                                                                      hintCast (hnatCast f) * HPrime.log p / hnatCast q3.n)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q10 + q5) fun h => q10 + q5 - q10) (Tropic.fork q8 6
                                                  (fun h => Tropic.Op.sub q8 (max (q10 + q5 - q10) 0) (q10 + q5 - q10)) (Tropic.fork q8 7 (fun h => max (q10 + q5 - q10) 0) fun h => q11))) }) 2 q9 13 rfl rfl
                                                have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 (Tropic.Op.subRow q8 q9 (Tropic.Step.zero q8))
                                                have q16 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzNeg _ _ _ q15)
                                                let q18 := Tropic.Step.two q8
                                                have q20 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q6) fun h => Tropic.Step.zero q8) (Tropic.fork q8 2 (fun h => q9) fun h =>
                                                                                      hintCast (hnatCast f) * HPrime.log p / hnatCast q3.n)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q10 + q5) fun h => q10 + q5 - q10) (Tropic.fork q8 6
                                                  (fun h => Tropic.Op.sub q8 (max (q10 + q5 - q10) 0) (q10 + q5 - q10)) (Tropic.fork q8 7 (fun h => max (q10 + q5 - q10) 0) fun h => q11))) }) 5 (q10 + q5 - q10) 13 rfl rfl
                                                have q21 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q6) fun h => Tropic.Step.zero q8) (Tropic.fork q8 2 (fun h => q9) fun h =>
                                                                                      hintCast (hnatCast f) * HPrime.log p / hnatCast q3.n)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q10 + q5) fun h => q10 + q5 - q10) (Tropic.fork q8 6
                                                  (fun h => Tropic.Op.sub q8 (max (q10 + q5 - q10) 0) (q10 + q5 - q10)) (Tropic.fork q8 7 (fun h => max (q10 + q5 - q10) 0) fun h => q11))) }) 3 (hintCast
                                                  (hnatCast f) * HPrime.log p / hnatCast q3.n) 13 rfl rfl
                                                have q22 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q6) fun h => Tropic.Step.zero q8) (Tropic.fork q8 2 (fun h => q9) fun h =>
                                                                                      hintCast (hnatCast f) * HPrime.log p / hnatCast q3.n)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q10 + q5) fun h => q10 + q5 - q10) (Tropic.fork q8 6
                                                  (fun h => Tropic.Op.sub q8 (max (q10 + q5 - q10) 0) (q10 + q5 - q10)) (Tropic.fork q8 7 (fun h => max (q10 + q5 - q10) 0) fun h => q11))) }) 4 (q10 + q5) 13 rfl rfl
                                                have q23 := Tropic.Op.subRow q8 (q10 + q5) (hintCast (hnatCast f) * HPrime.log p / hnatCast q3.n)
                                                have q24 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 6 _ 13 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro q8 _ 7 _ 13 rfl rfl) (@Tropic.Op.subRow q8 _ _))
                                                have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q20 _ _ q21 _ _ q22 q23) _ q24
                                                have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 _ _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 3 _ 13 rfl rfl) q9 _ q14 _ _
                                                  (@Tropic.spot_intro q8 _ 4 _ 13 rfl rfl) rfl)) _ q25
                                                have q27 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q6) fun h => Tropic.Step.zero q8) (Tropic.fork q8 2 (fun h => q9) fun h =>
                                                                                      hintCast (hnatCast f) * HPrime.log p / hnatCast q3.n)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q10 + q5) fun h => q10 + q5 - q10) (Tropic.fork q8 6
                                                  (fun h => Tropic.Op.sub q8 (max (q10 + q5 - q10) 0) (q10 + q5 - q10)) (Tropic.fork q8 7 (fun h => max (q10 + q5 - q10) 0) fun h => q11))) }) 7 (max (q10 + q5 - q10) 0) 13 rfl rfl
                                                have q28 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q6) fun h => Tropic.Step.zero q8) (Tropic.fork q8 2 (fun h => q9) fun h =>
                                                                                      hintCast (hnatCast f) * HPrime.log p / hnatCast q3.n)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q10 + q5) fun h => q10 + q5 - q10) (Tropic.fork q8 6
                                                  (fun h => Tropic.Op.sub q8 (max (q10 + q5 - q10) 0) (q10 + q5 - q10)) (Tropic.fork q8 7 (fun h => max (q10 + q5 - q10) 0) fun h => q11))) }) 6 (Tropic.Op.sub q8 (max (q10 + q5 - q10) 0)
                                                  (q10 + q5 - q10)) 13 rfl rfl
                                                have q29 := Tropic.Op.maxX q8 (q10 + q5 - q10) (Tropic.Step.zero q8)
                                                let q35 := q3.bar
                                                have q36 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.u) q35 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                have q37 := Tropic.Step.cmp_link q8 (Scale.v q3.r) q35 q11 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q36)
                                                have q46 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q6) fun h => Tropic.Step.zero q8) (Tropic.fork q8 2 (fun h => q9) fun h =>
                                                                                      hintCast (hnatCast f) * HPrime.log p / hnatCast q3.n)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q10 + q5) fun h => q10 + q5 - q10) (Tropic.fork q8 6
                                                  (fun h => Tropic.Op.sub q8 (max (q10 + q5 - q10) 0) (q10 + q5 - q10)) (Tropic.fork q8 7 (fun h => max (q10 + q5 - q10) 0) fun h => q11))) }) 8 q11 13 rfl rfl
                                                have q47 := @Iff.mp _ (¬Tropic.Cmp q8 q4 q11 (max (q10 + q5 - q10) 0)) (@Iff.refl _) l
                                                have q48 := Tropic.checked q8 ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q6) fun h => Tropic.Step.zero q8) (Tropic.fork q8 2 (fun h => q9) fun h =>
                                                                                   hintCast (hnatCast f) * HPrime.log p / hnatCast q3.n)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q10 + q5) fun h => q10 + q5 - q10) (Tropic.fork q8 6
                                                  (fun h => Tropic.Op.sub q8 (max (q10 + q5 - q10) 0) (q10 + q5 - q10)) (Tropic.fork q8 7 (fun h => max (q10 + q5 - q10) 0) fun h => q11))) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 13 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
                                                have q53 := fun (q1 : ¬AlmostEq q4 q5 0) => have q34 := (fun (q33 : ¬Tropic.Cmp q8 q4 q11 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q38 := (Tropic.Step.cmp_link _ _ _ _
                                                  (Classical.byContradiction q34) q37 :); have q50 := (fun (q17 : Tropic.Cmp q8 q18 q6 q9) => have q40 := (fun (q32 : Tropic.Good q8 true true q9) => have q39 := (Tropic.Step.sign_zero q8 q9
                                                  (fare_nonneg q2 p d) q32 :); (Tropic.Step.cmp_link _ _ _ _ q17 q38 q39 :) :); have q42 := (fun (q19 : ¬Tropic.Promo q8 true q9 (max (q10 + q5 - q10) 0)) =>
                                                  have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q27 q19) (Tropic.Pack.spot (Nat.pow 13 6))
                                                  (Tropic.Lin.ofGood _ _ true q9 false _ _ q28 q29) :); have q31 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q26) _ q30 :); (Tropic.Lin.finish q8
                                                  ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q6) fun h => Tropic.Step.zero q8) (Tropic.fork q8 2 (fun h => q9) fun h => hintCast
                                                       (hnatCast f) * HPrime.log p / hnatCast q3.n)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q10 + q5) fun h => q10 + q5 - q10) (Tropic.fork q8 6 (fun h => Tropic.Op.sub q8 (max
                                                  (q10 + q5 - q10) 0) (q10 + q5 - q10)) (Tropic.fork q8 7 (fun h => max (q10 + q5 - q10) 0) fun h => q11))) }) true q9 true (Tropic.Pack.spot (Nat.pow 13 2)) q14 (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 13 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 13 7))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.spot (Nat.pow 13 6)))) q31 0 (@Tropic.checked q8 _ _ 13 rfl rfl) q40 :) :);
                                                  have q43 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q42) :); have q44 := (Tropic.Step.cmp_link _ q18 _ _ q43 (Tropic.Step.cmp_link _ _ _ _ q17 q38) :);
                                                  have q45 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 _ q4 q4 q11 _ (@Tropic.spot_intro q8 _ 8 q11 13 rfl rfl) q6 _ q12 (Classical.byContradiction q34) q37
                                                  (@Tropic.Mag.rootMark q8 q4)) _ (@Tropic.Mag.plus q8 _ q4 _ (@Tropic.Mag.weak q8 _ q4 q18 q6 _ q12 q9 _ q14 q17 q38 (@Tropic.Mag.twoMark q8 q4)) _
                                                  (@Tropic.Mag.weak q8 _ q4 q18 q9 _ q14 _ _ q27 q43 (Tropic.Step.cmp_link _ _ _ _ q17 q38) (@Tropic.Mag.twoMark q8 q4))) :);
                                                  have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q46 q47 q44 _ q45 q48 :); (Tropic.Mag.finish _ _ q49 :) :); have q51 := (Tropic.Lin.plus q8
                                                  ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q6) fun h => Tropic.Step.zero q8) (Tropic.fork q8 2 (fun h => q9) fun h => hintCast
                                                       (hnatCast f) * HPrime.log p / hnatCast q3.n)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q10 + q5) fun h => q10 + q5 - q10) (Tropic.fork q8 6 (fun h => Tropic.Op.sub q8 (max
                                                  (q10 + q5 - q10) 0) (q10 + q5 - q10)) (Tropic.fork q8 7 (fun h => max (q10 + q5 - q10) 0) fun h => q11))) }) false q6 (Tropic.Pack.spot (Nat.pow 13 1))
                                                  (Tropic.Lin.ofGood _ _ false q6 false _ _ q13 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q14 q50) :);
                                                  (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q16 _ q51) 0 (@Tropic.checked q8 _ _ 13 rfl rfl) q38 :)
                                                exact Classical.byContradiction q53))
  rw [z.rowPower_add hp hs ha]
  unfold Hom.range at *
  rw [Hom.image_comp,k]

end Boat
end OAI.NumberTheory.RankCircuits.Square
