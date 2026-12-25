-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Rebase.Knot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open HX.Obj
namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {s p} (hs : z.Live s) (hp : z.Has p)
include u hs hp

/-- At digit prefix length b, even the *sum*
of the p^e suffix and h-roll images splits on knot. -/
theorem prefix_split {b h} {e : ℕˢ} (hb : z.Width b)
    (he : b =ₐ[z.sharp.v] z.fare p e) (hh : z.G.Mod h)
    (g : b + h * s.b ≤ₐ[z.sharp.v] s.t * p.log) :
    let K := z.knot U s p .canon
    let D := (z.powY s p .canon e).range
    let E := (z.Y s p .canon).rollIm (z.G.res h)
    K ⊓ (D ⊔ E) ≤ K ⊓ D ⊔ K ⊓ E := by
  rcases le_total h 0 with neg|pos
  · have t : (z.Y s p .canon).rollIm (z.G.res h) = ⊤ :=
      top_unique (le_trans (rollIm_zero).ge (rollIm_anti _ (by (set_option backward.isDefEq.respectTransparency false in
                                                                let q2 := z.toSettings
                                                                let q3 := q2.G
                                                                let q4 := Scale.res q3 h
                                                                have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                let q8 := Scale.R.val q4
                                                                let q9 := Tropic.Step.one q7
                                                                let q10 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q8 (@Scale.R.val q3 0)
                                                                let q11 : (Tropic.Basis q7) := { base := 9, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h_1 => h - q8) (Tropic.fork q7 1 (fun h => q9) fun h => q10)) (Tropic.fork q7 3
                                                                  (fun h => q8) (Tropic.fork q7 4 (fun h_1 => h) fun h => Tropic.Step.zero q7)) }
                                                                have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q11 0 (h - q8) 9 rfl rfl) _ _ (Tropic.spot_intro q7 q11 3 q8 9 rfl rfl) _ _ (Tropic.spot_intro q7 q11 4 h 9 rfl rfl)
                                                                  (Tropic.Op.subRow q7 h q8)
                                                                have q13 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                                                have q14 := Tropic.Lin.ofGood _ _ true q8 true _ _ (Tropic.spot_intro q7 q11 4 h 9 rfl rfl) neg
                                                                let q24 := Tropic.Step.two q7
                                                                let q26 := Scale.v q3
                                                                let q29 := q2.bar
                                                                have q30 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q29 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                have q31 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q29 q9 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q30)
                                                                have q34 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 q10 _ (Tropic.spot_intro q7 q11 2 q10 9 rfl rfl) _ _
                                                                  (@Tropic.spot_intro q7 q11 5 _ 9 rfl rfl) q8 _ (Tropic.spot_intro q7 q11 3 q8 9 rfl rfl) (@Tropic.Op.subRow q7 q8 _)))
                                                                have q35 := Tropic.spot_intro q7 q11 5 (Tropic.Step.zero q7) 9 rfl rfl
                                                                have q36 := Tropic.Lin.ofGood _ _ false q10 false _ _ q35 rfl
                                                                have q44 := @Iff.mp _ (¬Tropic.Cmp q7 q26 q9 (h - q8)) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q3 h) hh)
                                                                have q45 := Tropic.checked q7 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                                                                have q47 := fun (q1 : ¬q4 ≤ 0) => have q17 := (fun (q16 : Tropic.Good q7 true true q8) => q1 (@Iff.mpr _ _ (@RTrop.le q3 q4 _) q16) :); have q19 := (fun
                                                                  (q5 : ¬Tropic.Promo q7 false q8 (h - q8)) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) q14 (Tropic.Pack.spot (Nat.pow 9 0))
                                                                  (@Tropic.Lin.ofNotPromo q7 q11 q8 _ _ _ (Tropic.spot_intro q7 q11 0 (h - q8) 9 rfl rfl) q5) :); (Tropic.Lin.finish q7 q11 true q8 true (Tropic.Pack.spot (Nat.pow 9 3))
                                                                  (@Tropic.spot_intro q7 _ 3 q8 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot
                                                                  (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.spot (Nat.pow 9 0))))
                                                                  (Tropic.Lin.plus _ _ _ _ _ q13 _ q15) 0 (@Tropic.checked q7 q11 _ 9 rfl rfl) q17 :) :); have q20 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q19) :);
                                                                  have q23 := (fun (q21 : Tropic.Good q7 false false q8) => have q22 := (@Iff.mpr _ (Tropic.Good q7 true true q8) (@RTrop.le q3 q4 0) (Tropic.Step.of_zero q7 q8 true q21) :);
                                                                  (q1 q22 :) :); have q28 := (fun (q25 : ¬Tropic.Cmp q7 q26 q9 q10) => @Iff.mp _ (¬¬Grow q26 1 q10) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap q3 q4 _) (@Iff.mpr _ _
                                                                  (@Iff.refl _) q23)) (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q11 1 q9 9 rfl rfl) _ _
                                                                  (Tropic.spot_intro q7 q11 2 q10 9 rfl rfl) (Classical.byContradiction q28) q31 (Tropic.Mag.rootMark q7 q26) :); have q39 := (Tropic.Step.cmp_link _ _ _ _
                                                                  (Classical.byContradiction q28) q31 :); have q41 := (fun (q33 : ¬Tropic.Cmp q7 q24 q10 q8) => have q37 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                  (Tropic.spot_intro q7 q11 3 q8 9 rfl rfl) q33 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 5)) q36 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 9 3))) q37 :); (Tropic.Lin.finish q7 q11 false q10 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q7 q11 2 q10 9 rfl rfl) (Tropic.Pack.plus
                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))))
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q38) 0
                                                                  (@Tropic.checked q7 q11 _ 9 rfl rfl) q39 :) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q11 2 q10 9 rfl rfl) _ _
                                                                  (Tropic.spot_intro q7 q11 3 q8 9 rfl rfl) (Classical.byContradiction q41) q39 (Tropic.Mag.twoMark q7 q26) :); have q43 := (Tropic.Mag.plus _ _ _ _
                                                                  (@Tropic.Mag.weak q7 q11 q26 q24 q8 _ (Tropic.spot_intro q7 q11 3 q8 9 rfl rfl) _ _ (Tropic.spot_intro q7 q11 0 (h - q8) 9 rfl rfl) q20 q23
                                                                  (@Tropic.Mag.twoMark q7 q26)) _ q42 :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q11 0 (h - q8) 9 rfl rfl) _ _
                                                                  (Tropic.spot_intro q7 q11 1 q9 9 rfl rfl) q44 (Tropic.Step.cmp_link _ q24 _ _ q20 q23) _ (Tropic.Mag.plus _ _ _ _ q32 _ q43) q45 :); (Tropic.Mag.finish _ _ q46 :)
                                                                exact Classical.byContradiction q47))))
    rw [t]
    simp
  let x := s.t * p.log
  have slim : z.Slim x := by unfold x; (set_option backward.isDefEq.respectTransparency false in
                                        let q2 := z.toParams
                                        let q3 := Slot.t s * HPrime.log p
                                        have q4 := And.left (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
                                        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                        let q7 := Scale.v (Params.basic q2)
                                        let q8 := Params.ledge q2
                                        let q9 := Tropic.Step.one q6
                                        have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q9) (@Iff.refl _) q4
                                        let q11 := q2.toSettings
                                        have q12 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (Params.bigger q2)) q11.bar q9) (@Iff.refl _) (@And.right _ _ (@Params.gaps_bigger q2))
                                        have q13 := Tropic.Step.cmp_link q6 (Scale.v q11.r) q11.bar q9 (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ q12)
                                        have q15 := Tropic.Op.ltNot q6 (Tropic.Step.zero q6) (Slot.t s)
                                        have q17 := fun (q14 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) q15 (Slot.t_pos s) (Tropic.Step.of_zero q6 (Slot.t s) true q14)
                                        have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        let q20 := Tropic.Op.inv q6 2
                                        have q21 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q6 q9 2) (Tropic.Op.oneRow q6)
                                        let q22 := Params.slotCap q2
                                        let q23 := Tropic.Op.sub q6 q8 q9
                                        let q24 := Params.floorWide q2
                                        let q25 : (Tropic.Basis q6) := { base := 17, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Slot.t s) fun h =>
                                                                           HPrime.log p)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q22) (Tropic.fork q6 6 (fun h => q22) fun h => q23)))
                                                                           (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q24) fun h => Tropic.Step.cost q6 q24) (Tropic.fork q6 10 (fun h => q7) fun h =>
                                          Tropic.Step.cost q6 q7)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => 1 / 2) fun h => q20) (Tropic.fork q6 14 (fun h => Tropic.Op.sub q6 (1 / 2) (HPrime.log p)) (Tropic.fork q6 15 (fun h =>
                                          Tropic.Op.sub q6 q3 q8) fun h => Tropic.Op.sub q6 (Slot.t s) q22)))) }
                                        have q26 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q25 12 (1 / 2) 17 rfl rfl) _ _ (Tropic.spot_intro q6 q25 13 q20 17 rfl rfl) _ _ q21
                                        have q27 := Tropic.spot_intro q6 q25 3 (HPrime.log p) 17 rfl rfl
                                        have q28 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q25 14 _ 17 rfl rfl) _ _ q27 _ _ (Tropic.spot_intro q6 q25 12 (1 / 2) 17 rfl rfl) (Tropic.Op.subRow q6 (1 / 2) (HPrime.log p))
                                        have q29 := Tropic.Lin.ofZero _ _ true q20 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q28)
                                        have q30 := Tropic.spot_intro q6 q25 14 (Tropic.Op.sub q6 (1 / 2) (HPrime.log p)) 17 rfl rfl
                                        have q31 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q6 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                        have q33 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                        have q35 := fun (q18 : ¬Tropic.Promo q6 true q20 (HPrime.log p)) => have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))
                                          (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q27 q18) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 14))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q30 q31) :);
                                          (Tropic.Lin.finish q6 q25 true q20 true (Tropic.Pack.spot (Nat.pow 17 13)) (@Tropic.spot_intro q6 _ 13 q20 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                             (Tropic.Pack.spot (Nat.pow 17 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 13)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 14))
                                             (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 17 14))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q32) 0 (@Tropic.checked q6 q25 _ 17 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q33) :)
                                        have q36 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q35)
                                        have q39 := fun (q37 : Tropic.Good q6 false false q20) => Tropic.Op.scalePos _ _ _ _ q33 (Tropic.Step.of_zero _ _ true q37)
                                        let q40 := Tropic.Step.two q6
                                        have q41 := Tropic.Step.prod_nz q6 (Slot.t s) (HPrime.log p) q3 rfl q17 (Tropic.Step.cmp_link _ q40 _ _ q36 q39)
                                        have q42 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q25 2 (Slot.t s) 17 rfl rfl) _ _ q27 _ _ (Tropic.spot_intro q6 q25 4 q3 17 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q3) q41
                                        let q43 := Scale.v q11.u
                                        have q44 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q7 q22) q24) q43) _ q42
                                        have q45 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q7 q22) q24) q43)
                                        have q46 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q45)
                                        have q47 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q25 5 _ 17 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q46)
                                        have q48 := @Iff.mp _ (¬Tropic.Cmp q6 q43 q22 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                        have q49 := Tropic.spot_intro q6 q25 5 (Tropic.Step.cost q6 q22) 17 rfl rfl
                                        have q50 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q7 q22) q24) q43)
                                        have q51 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q6 q25 6 q22 17 rfl rfl) _ _ q49 (Tropic.Step.cost_lb q6 q22) (Tropic.Step.cmp_z _ _ _ _ q48) q50
                                        have q52 := Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.plus _ _ _ _ q47 _ q51)
                                        have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q25 _ (@Tropic.Lin.rscale q6 q25 q20 _ (Tropic.spot_intro q6 q25 13 q20 17 rfl rfl) q9 _
                                          (@Tropic.spot_intro q6 q25 0 q9 17 rfl rfl) 2 1 q33)) _ (@Tropic.Lin.rzNeg q6 q25 _ (@Tropic.Lin.radd q6 q25 q23 _ (Tropic.spot_intro q6 q25 7 q23 17 rfl rfl) q9 _
                                          (@Tropic.spot_intro q6 q25 0 q9 17 rfl rfl) q8 _ (Tropic.spot_intro q6 q25 1 q8 17 rfl rfl) (@Tropic.Op.subRow q6 q8 q9)))
                                        have q56 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q7 q43) q22) q24)
                                        have q57 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q56)
                                        have q58 := Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q6 q25 0 q9 17 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q11 p) hp) (Tropic.Step.cmp_link _ q40 _ _ q36 q39)
                                          (Tropic.Mag.rightMark _ _ _ _ q57)
                                        have q61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q25 _ _ (@Tropic.Mag.ofOne q6 q25 _ (Tropic.spot_intro q6 q25 0 q9 17 rfl rfl))) _ (@Tropic.Mag.plus q6 q25 _ _
                                          (@Tropic.Mag.marked q6 q25 _ q22 _ q49 (@Tropic.Mag.rightMark q6 _ _ q22 (Tropic.Mag.leftMark _ _ _ _ q56))) _ (@Tropic.Mag.weak q6 q25 _ q40 q22 _
                                          (Tropic.spot_intro q6 q25 6 q22 17 rfl rfl) _ _ q49 (Tropic.Step.cost_lb q6 q22) (Tropic.Step.cmp_z _ _ _ _ q48) (@Tropic.Mag.twoMark q6 _)))
                                        have q62 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q25 6 q22 17 rfl rfl) q48 q13 _ q61 (@Tropic.checked q6 q25 _ 17 rfl rfl)
                                        have q63 := @Iff.mp _ (¬Tropic.Cmp q6 q22 q24 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                        have q64 := @Iff.mp _ (¬Tropic.Cmp q6 q43 q24 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                        have q65 := Tropic.spot_intro q6 q25 9 (Tropic.Step.cost q6 q24) 17 rfl rfl
                                        have q66 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q7 q43) q22) q24)
                                        have q67 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q6 q25 8 q24 17 rfl rfl) _ _ q65 (Tropic.Step.cost_lb q6 q24) (Tropic.Step.cmp_z _ _ _ _ q64) q66
                                        have q68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q25 _ q24 _ (@Tropic.spot_intro q6 q25 9 _ 17 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q24 q56)) _ q67
                                        have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q25 _ _ (@Tropic.Mag.ofOne q6 q25 _ (Tropic.spot_intro q6 q25 0 q9 17 rfl rfl))) _ q68
                                        have q70 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q25 8 q24 17 rfl rfl) q63 q13 _ q69 (@Tropic.checked q6 q25 _ 17 rfl rfl)
                                        have q72 := @Iff.mp _ (¬Tropic.Cmp q6 q24 q7 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
                                        have q73 := @Iff.mp _ (¬Tropic.Cmp q6 q43 q7 q9) (@Iff.refl _) (@And.left _ _ (@Params.gaps_basic q2))
                                        have q74 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q6 q25 10 q7 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q25 11 _ 17 rfl rfl) (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q73) q66
                                        have q75 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q25 _ q7 _ (@Tropic.spot_intro q6 q25 11 _ 17 rfl rfl) (@Tropic.Mag.leftMark q6 _ q7 q43 q57)) _ q74
                                        have q76 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q25 _ _ (@Tropic.Mag.ofOne q6 q25 _ (Tropic.spot_intro q6 q25 0 q9 17 rfl rfl))) _ q75
                                        have q77 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q25 10 q7 17 rfl rfl) q72 q13 _ q76 (@Tropic.checked q6 q25 _ 17 rfl rfl)
                                        have q79 := fun (q55 : Tropic.Cmp q6 q40 q8 q20) => have q59 := (Tropic.Mag.plus _ _ _ _ q58 _ (@Tropic.Mag.plus q6 q25 _ _ (@Tropic.Mag.weak q6 q25 _ q40 q20 _
                                          (Tropic.spot_intro q6 q25 13 q20 17 rfl rfl) _ _ q27 q36 q39 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q25 _ q40 q8 _ (Tropic.spot_intro q6 q25 1 q8 17 rfl rfl) q20 _
                                          (Tropic.spot_intro q6 q25 13 q20 17 rfl rfl) q55 (@Tropic.Step.cmp_z q6 q7 q8 q9 q10) (@Tropic.Mag.twoMark q6 _))) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                          (Tropic.spot_intro q6 q25 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q25 1 q8 17 rfl rfl) q10 q13 _ q59 (@Tropic.checked q6 q25 _ 17 rfl rfl) :); have q71 := (Tropic.Mag.joinOut _ _ _ _
                                          (Tropic.Mag.joinOut _ _ _ _ q60 q62) q70 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q71 q77) :)
                                        have q80 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q25 13 q20 17 rfl rfl) q79
                                        have q81 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 13)) q80 2
                                        have q86 := fun (q53 : ¬Tropic.Cmp q6 q40 q8 q23) => have q82 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q25 7 q23 17 rfl rfl) q53 :);
                                          have q83 := (Tropic.Lin.plus _ _ _ _ _ q81 (Tropic.Pack.spot (Nat.pow 17 7)) q82 :); have q84 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q54) _ q83 :);
                                          (Tropic.Lin.finish q6 q25 false q8 false (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q6 q25 1 q8 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 13)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                             (Nat.pow 17 13)) 2) (Tropic.Pack.spot (Nat.pow 17 7)))) q84 0 (@Tropic.checked q6 q25 _ 17 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q10) :)
                                        have q87 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q25 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q25 7 q23 17 rfl rfl) (Classical.byContradiction q86) (Tropic.Step.cmp_z _ _ _ _ q10) q50
                                        have q88 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q25 _ q43 _ _ q27 q9 _ (@Tropic.spot_intro q6 q25 0 q9 17 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q11 p) hp)
                                          (Tropic.Step.cmp_link _ q40 _ _ q36 q39) (@Tropic.Mag.rightMark q6 _ _ q43 q45)) _ q87
                                        have q90 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q25 _ (@Tropic.Lin.radd q6 q25 _ _ (@Tropic.spot_intro q6 q25 15 _ 17 rfl rfl) q8 _ (Tropic.spot_intro q6 q25 1 q8 17 rfl rfl) q3 _
                                          (Tropic.spot_intro q6 q25 4 q3 17 rfl rfl) (@Tropic.Op.subRow q6 q3 q8))) _ q54
                                        have q96 := fun (q94 : ¬Tropic.Good q6 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) q15 (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q94)
                                        have q99 := fun (q97 : ¬Tropic.Good q6 true false (HPrime.log p)) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q35) (Tropic.Step.sign_cover _ _ q97)
                                        have q100 := Tropic.Step.prod_sign q6 (Slot.t s) (HPrime.log p) q3 rfl false false (Classical.byContradiction q96) (Classical.byContradiction q99)
                                        have q106 := fun (q104 : ¬Tropic.Good q6 true false q20) => Tropic.Op.scalePos _ _ _ _ q33 (Tropic.Step.sign_cover _ _ q104)
                                        have q107 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q6 q25 13 q20 17 rfl rfl) (Classical.byContradiction q106)
                                        have q108 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 13)) q107 2
                                        have q112 := fun (q110 : Tropic.Good q6 true true q23) => @Iff.mp (1 < q8) _ (Tropic.Op.ltNot q6 q9 q8) (@And.left _ _ (@Params.ledge_gaps q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q8 q9) q110)
                                        have q118 := fun (q115 : Tropic.Good q6 false false q23) => have q116 := (@Iff.mpr _ (Tropic.Good q6 true true q23) (Tropic.Op.leSub q6 q8 q9) (Tropic.Step.of_zero _ _ true q115) :);
                                          (@Iff.mp (1 < q8) _ (Tropic.Op.ltNot q6 q9 q8) (And.left (Params.ledge_gaps q2)) q116 :)
                                        have q122 := Tropic.spot_intro q6 q25 16 (Tropic.Op.sub q6 (Slot.t s) q22) 17 rfl rfl
                                        have q123 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t s) q22)) (Tropic.Op.leSub q6 (Slot.t s) q22) (@And.right _ _ (@And.right _ _ hs))
                                        have q124 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q122 q123
                                        have q128 := fun (q120 : ¬Tropic.Promo q6 true (Slot.t s) q22) => have q121 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q25 6 q22 17 rfl rfl) q120 :);
                                          have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q121 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 16))) q124 :); have q126 := (Tropic.Lin.plus _ _ _ _ _
                                          (@Tropic.Lin.ofZero q6 q25 _ _ _ (@Tropic.Lin.radd q6 q25 _ _ (@Tropic.spot_intro q6 q25 16 _ 17 rfl rfl) q22 _ (Tropic.spot_intro q6 q25 6 q22 17 rfl rfl) _ _ (Tropic.spot_intro q6 q25 2
                                          (Slot.t s) 17 rfl rfl) (@Tropic.Op.subRow q6 _ q22))) _ q125 :); (Tropic.Lin.finish q6 q25 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro q6 q25 2 (Slot.t s) 17 rfl rfl)
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 16)) (Tropic.Pack.spot (Nat.pow 17 6)))
                                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))
                                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 16))))) q126 0 (@Tropic.checked q6 q25 _ 17 rfl rfl) (@Iff.mp _ _ q15
                                          (Slot.t_pos s)) :)
                                        have q129 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q128)
                                        have q130 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q6 q25 2 (Slot.t s) 17 rfl rfl) _ _ (Tropic.spot_intro q6 q25 6 q22 17 rfl rfl) q129 q17 q50
                                        have q133 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q25 _ _ (@Tropic.Mag.ofOne q6 q25 _ (Tropic.spot_intro q6 q25 0 q9 17 rfl rfl))) _ (@Tropic.Mag.plus q6 q25 _ _
                                          (@Tropic.Mag.marked q6 q25 _ q24 _ q65 (@Tropic.Mag.rightMark q6 _ _ q24 (Tropic.Mag.leftMark _ _ _ _ q45))) _ (@Tropic.Mag.weak q6 q25 _ q40 q24 _
                                          (Tropic.spot_intro q6 q25 8 q24 17 rfl rfl) _ _ q65 (Tropic.Step.cost_lb q6 q24) (Tropic.Step.cmp_z _ _ _ _ q64) q50))
                                        have q134 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q25 8 q24 17 rfl rfl) q63 q13 _ q133 (@Tropic.checked q6 q25 _ 17 rfl rfl)
                                        have q135 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q25 _ _ (@Tropic.Mag.ofOne q6 q25 _ (Tropic.spot_intro q6 q25 0 q9 17 rfl rfl))) _ (@Tropic.Mag.plus q6 q25 _ _
                                          (@Tropic.Mag.marked q6 q25 _ q7 _ (@Tropic.spot_intro q6 q25 11 _ 17 rfl rfl) (@Tropic.Mag.leftMark q6 _ q7 q22 q46)) _ (@Tropic.Mag.weak q6 q25 _ q40 q7 _
                                          (Tropic.spot_intro q6 q25 10 q7 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q25 11 _ 17 rfl rfl) (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q73) q50))
                                        have q136 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q25 10 q7 17 rfl rfl) q72 q13 _ q135 (@Tropic.checked q6 q25 _ 17 rfl rfl)
                                        have q138 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q25 6 q22 17 rfl rfl) q48 q13 _ (@Tropic.Mag.plus q6 q25 _ _
                                          (@Tropic.Mag.ofUnit q6 q25 _ _ (@Tropic.Mag.ofOne q6 q25 _ (Tropic.spot_intro q6 q25 0 q9 17 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q47 _ q51)) (@Tropic.checked q6 q25 _ 17 rfl rfl)
                                        have q140 := fun (q1 : ¬Params.Slim q2 q3) => have q102 := (fun (q93 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q3 q8)) => have q101 := (@And.intro (0 ≤ q3) _ q100 (@Iff.mpr _ _
                                          (@Tropic.Op.leSub q6 q3 q8) (@Tropic.Step.sign_cover q6 _ q93)) :); (q1 q101 :) :); have q103 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q6 q25 15 _ 17 rfl rfl)
                                          (Classical.byContradiction q102) :); have q109 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 15)) q103 _ q108 :); have q114 := (fun (q89 : ¬Tropic.Cmp q6 q40 q23 q3) =>
                                          have q91 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q25 4 q3 17 rfl rfl) q89 :); have q92 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q90) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 17 4))) q91 :); (Tropic.Lin.finish q6 q25 true q23 true (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.spot_intro q6 q25 7 q23 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 15)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))
                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 13)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 0)) 1))))
                                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))))) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 15)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 13)) 2))) (Tropic.Lin.plus _ _ _ _ _ q92 _ q109) 0
                                          (@Tropic.checked q6 q25 _ 17 rfl rfl) q112 :) :); have q119 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q25 7 q23 17 rfl rfl) _ _ (Tropic.spot_intro q6 q25 4 q3 17 rfl rfl)
                                          (Classical.byContradiction q114) q118 q50 :); have q131 := (Tropic.Mag.plus _ _ _ _ q88 _ (Tropic.Mag.plus _ _ _ _ q119 _ q130) :); have q132 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                          (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) q10 q13 _ (Tropic.Mag.plus _ _ _ _ q52 _ q131) (@Tropic.checked q6 q25 _ 17 rfl rfl) :);
                                          have q137 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q132 q134) q136 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q137 q138) :)
                                        exact Classical.byContradiction q140)
  have hx := z.slim_width slim
  have bx : b ≤ₐ[z.sharp.v] x := by unfold x; (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := z.toSettings
                                               let q3 := Scale.v q2.sharp
                                               have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                               let q7 := b - Slot.t s * HPrime.log p
                                               let q8 := max q7 0
                                               let q9 := Tropic.Step.zero q6
                                               let q10 := Tropic.Op.sub q6 q8 q9
                                               let q11 := Tropic.Step.one q6
                                               let q12 := HB.b (Slot.I s)
                                               let q13 : (Tropic.Basis q6) := { base := 25, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h_1 => max (b + h * Slot.b s - Slot.t s * HPrime.log p) 0)
                                                                                  fun h => q11) (Tropic.fork q6 2 (fun h => q8) fun h => q10)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q7) fun h => Slot.t s * HPrime.log p)
                                                                                  (Tropic.fork q6 6 (fun h => b) fun h => Tropic.Op.sub q6 q8 q7))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q9) fun h_1 =>
                                                 h * Slot.b s) (Tropic.fork q6 10 (fun h_1 => b + h * Slot.b s) fun h_1 => b + h * Slot.b s - Slot.t s * HPrime.log p)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h_1 => Tropic.Op.sub q6 (max
                                                 (b + h * Slot.b s - Slot.t s * HPrime.log p) 0) (b + h * Slot.b s - Slot.t s * HPrime.log p)) fun h => Tropic.Op.sub q6 q12 (HB.a (Slot.I s))) (Tropic.fork q6 14 (fun h => HB.a (Slot.I s))
                                                 fun h => q12))) }
                                               have q14 := Tropic.spot_intro q6 q13 7 (Tropic.Op.sub q6 q8 q7) 25 rfl rfl
                                               have q15 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q6 q13 4 q7 25 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q8 25 rfl rfl) (Tropic.Op.subRow q6 q8 q7)
                                               have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 3 q10 25 rfl rfl) _ _ (Tropic.spot_intro q6 q13 8 q9 25 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q8 25 rfl rfl)
                                                 (Tropic.Op.subRow q6 q8 q9)
                                               have q17 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                               have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ q7 _ (@Tropic.spot_intro q6 _ 4 q7 25 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 _ 25 rfl rfl) b _
                                                 (@Tropic.spot_intro q6 _ 6 b 25 rfl rfl) (@Tropic.Op.subRow q6 b _))) _ q17
                                               have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 5 _ 25 rfl rfl) _ _
                                                 (@Tropic.spot_intro q6 q13 10 _ 25 rfl rfl) (@Tropic.Op.subRow q6 _ _)) _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 12 _ 25 rfl rfl) _ _
                                                 (@Tropic.spot_intro q6 q13 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 0 _ 25 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                                               have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 b _ (@Tropic.spot_intro q6 q13 6 b 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 9 _ 25 rfl rfl) _ _
                                                 (@Tropic.spot_intro q6 q13 10 _ 25 rfl rfl) rfl)) _ q19
                                               have q21 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q20)
                                               have q22 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q9)
                                               have q23 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q13 8 q9 25 rfl rfl) q22
                                               let q26 := Tropic.Step.two q6
                                               have q29 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (Params.bigger z.toParams)) q2.bar q11) (@Iff.refl _) (@And.right _ _ (@Params.gaps_bigger _))
                                               have q30 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q11 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q29)
                                               have q32 := Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q6 q13 8 q9 25 rfl rfl) rfl
                                               have q36 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.swap (Tropic.Pack.times
                                                 (Tropic.Pack.spot (Nat.pow 25 2)) 1))) 25 rfl rfl
                                               have q43 := Tropic.spot_intro q6 q13 9 (h * Slot.b s) 25 rfl rfl
                                               have q46 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 13 _ 25 rfl rfl) _ _
                                                 (@Tropic.spot_intro q6 q13 14 _ 25 rfl rfl) q12 _ (Tropic.spot_intro q6 q13 15 q12 25 rfl rfl) (@Tropic.Op.subRow q6 q12 _)))
                                               have q47 := Tropic.spot_intro q6 q13 14 (HB.a (Slot.I s)) 25 rfl rfl
                                               have q48 := Tropic.Step.inv_good q6 (HB.a (Slot.I s)) ((Slot.a s)⁻¹) rfl true false
                                               have q51 := fun (q49 : ¬Tropic.Good q6 true false (Slot.a s)⁻¹) => @Iff.mp (0 < HB.a (Slot.I s)) (¬Tropic.Good q6 true true (HB.a (Slot.I s))) (Tropic.Op.ltNot q6 q9 (HB.a (Slot.I s)))
                                                 (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 _ _ rfl _ _) (@Tropic.Step.sign_cover q6 _ q49))
                                               have q52 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ q47 (Iff.mp q48 (Classical.byContradiction q51))
                                               have q55 := fun (q53 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q12 (HB.a (Slot.I s)))) => Iff.mp (Tropic.Op.ltNot q6 (HB.a (Slot.I s)) q12) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                                 (@Tropic.Op.leSub q6 q12 _) (@Tropic.Step.sign_cover q6 _ q53))
                                               have q56 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q6 q13 13 _ 25 rfl rfl) (Classical.byContradiction q55)
                                               have q57 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 14)) q52 (Tropic.Pack.spot (Nat.pow 25 13)) q56
                                               have q59 := fun (q45 : ¬Tropic.Good q6 true false q12) => Tropic.Lin.finish q6 q13 true q12 false (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.spot_intro q6 q13 15 q12 25 rfl rfl)
                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 25 15))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 13)))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q57) 0 (@Tropic.checked q6 q13 _ 25 rfl rfl) q45
                                               have q60 := Tropic.Step.prod_sign q6 h q12 (h * Slot.b s) rfl false false pos (Classical.byContradiction q59)
                                               have q61 := fun (q44 : Tropic.Promo q6 false q10 (h * Slot.b s)) => Tropic.Step.promo_sign _ _ _ _ q44 q60
                                               have q63 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q6 q13 12 _ 25 rfl rfl) (@Tropic.Op.maxX q6 _ q9)
                                               have q77 := Tropic.spot_intro q6 q13 0 (max (b + h * Slot.b s - Slot.t s * HPrime.log p) 0) 25 rfl rfl
                                               have q78 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q11 (max (b + h * Slot.b s - Slot.t s * HPrime.log p) 0)) (@Iff.refl _) g
                                               have q79 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))))) 25 rfl rfl
                                               have q81 := fun (q1 : ¬AlmostLE q3 b (Slot.t s * HPrime.log p)) => have q28 := (fun (q27 : ¬Tropic.Cmp q6 q3 q11 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :);
                                                 have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q30 :); have q38 := (fun (q25 : ¬Tropic.Cmp q6 q26 q8 q10) => have q33 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                 (Tropic.spot_intro q6 q13 3 q10 25 rfl rfl) q25 :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q32 (Tropic.Pack.spot (Nat.pow 25 3)) q33 :);
                                                 have q35 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q13 _ q8 _ (Tropic.Lin.rzNeg _ _ _ q16)) _ q34 :); (Tropic.Lin.finish q6 q13 false q8 false (Tropic.Pack.spot (Nat.pow 25 2))
                                                 (Tropic.spot_intro q6 q13 2 q8 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 3)))) q35 0 q36 q31 :) :); have q40 := (fun
                                                 (q24 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q8 q7)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q31 (Tropic.Op.maxComp q6 q7 q9 q24) :);
                                                 have q41 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q40) :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q23 (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 25 7))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q14 q41) :); have q70 := (fun (q67 : Tropic.Good q6 true true q10) => have q68 := (Tropic.Step.sign_zero _ q10
                                                 (Tropic.Op.maxY q6 q7 q9) q67 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q31 q68 :) :); have q72 := (fun (q4 : ¬Tropic.Promo q6 true q10 (max
                                                 (b + h * Slot.b s - Slot.t s * HPrime.log p) 0)) => have q62 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q13 0 _ 25 rfl rfl) q4 :); have q64 := (Tropic.Lin.plus _ _ _ _
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q62 (Tropic.Pack.spot (Nat.pow 25 12)) q63 :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 9))
                                                 (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q43 q61) _ q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q21 _ q42) _ q65 :); (Tropic.Lin.finish q6 q13 true q10 true
                                                 (Tropic.Pack.spot (Nat.pow 25 3)) (@Tropic.spot_intro q6 _ 3 q10 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.swap
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))))))) (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.spot (Nat.pow 25 12))))) q66 0 (@Tropic.checked q6 q13 _ 25 rfl rfl) q70 :) :); have q73 := (Tropic.Step.promo_cmp _ _ _ _
                                                 (Classical.byContradiction q72) :); have q74 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q31 :); have q75 := (Tropic.Mag.weak _ _ _ _ _ _
                                                 (Tropic.spot_intro q6 q13 1 q11 25 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q8 25 rfl rfl) (Classical.byContradiction q28) q30 (Tropic.Mag.rootMark q6 q3) :);
                                                 have q76 := (Tropic.Mag.plus _ _ _ _ q75 _ (@Tropic.Mag.plus q6 q13 q3 _ (@Tropic.Mag.weak q6 q13 q3 q26 q8 _ (Tropic.spot_intro q6 q13 2 q8 25 rfl rfl) q10 _
                                                 (Tropic.spot_intro q6 q13 3 q10 25 rfl rfl) (Classical.byContradiction q38) q31 (@Tropic.Mag.twoMark q6 q3)) _ (@Tropic.Mag.weak q6 q13 q3 q26 q10 _
                                                 (Tropic.spot_intro q6 q13 3 q10 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 0 _ 25 rfl rfl) q73 q74 (@Tropic.Mag.twoMark q6 q3))) :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ q77 _ _
                                                 (Tropic.spot_intro q6 q13 1 q11 25 rfl rfl) q78 (Tropic.Step.cmp_link _ q26 _ _ q73 q74) _ q76 q79 :); (Tropic.Mag.finish _ _ q80 :)
                                               exact Classical.byContradiction q81)
  let y := max 0 (x-b)
  have hy : z.Width y := by unfold y; (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := z.toParams
                                       let q3 := max 0 (x - b)
                                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                       let q7 := Tropic.Step.one q6
                                       let q9 := Tropic.Step.zero q6
                                       let q10 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => x) fun h => Tropic.Op.sub q6 q3 q9))
                                                                          (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q9) fun h => x - b) (Tropic.fork q6 6 (fun h => b) fun h => Tropic.Op.sub q6 q3 (x - b))) }
                                       have q11 := Tropic.spot_intro q6 q10 3 (Tropic.Op.sub q6 q3 q9) 11 rfl rfl
                                       have q12 := Tropic.Lin.radd _ _ _ _ q11 _ _ (Tropic.spot_intro q6 q10 4 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q10 1 q3 11 rfl rfl) (Tropic.Op.subRow q6 q3 q9)
                                       have q13 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                       have q14 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q9)
                                       have q15 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q6 q10 4 q9 11 rfl rfl) q14
                                       have q16 := Tropic.Lin.ofGood _ _ true q3 false _ _ q11 (Tropic.Op.maxX q6 q9 (x - b))
                                       have q17 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q15 (Tropic.Pack.spot (Nat.pow 11 3)) q16
                                       have q19 := fun (q8 : ¬Tropic.Good q6 true false q3) => Tropic.Lin.finish q6 q10 true q3 false (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q6 _ 1 q3 11 rfl rfl) (Tropic.Pack.plus
                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q17) 0 (@Tropic.checked q6 q10 _ 11 rfl rfl) q8
                                       let q22 := Tropic.Step.two q6
                                       let q23 := q2.toSettings
                                       have q24 := @Iff.mp _ (¬Tropic.Cmp q6 q22 (Scale.v q23.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                       have q25 := Tropic.Step.cmp_link q6 (Scale.v q23.sharp) (Scale.v q23.G) q7 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q24)
                                       have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 5 _ 11 rfl rfl) b _ (@Tropic.spot_intro q6 q10 6 b 11 rfl rfl) x _
                                         (Tropic.spot_intro q6 q10 2 x 11 rfl rfl) (@Tropic.Op.subRow q6 x b))) _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 7 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 5 _ 11 rfl rfl) q3 _
                                         (Tropic.spot_intro q6 q10 1 q3 11 rfl rfl) (@Tropic.Op.subRow q6 q3 _))
                                       have q30 := Tropic.Lin.ofGood _ _ true q3 false _ _ (Tropic.spot_intro q6 q10 6 b 11 rfl rfl) (@And.left _ _ hb)
                                       have q32 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q9)
                                       have q33 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q6 q10 4 q9 11 rfl rfl) q32
                                       have q51 := fun (q1 : ¬Params.Width q2 q3) => have q21 := (fun (q4 : Tropic.Cmp q6 (Scale.v (Params.d q2)) q3 q7) => have q20 := (@And.intro (0 ≤ q3) (Scale.Mod (Params.d q2) q3)
                                         (Classical.byContradiction q19) q4 :); (q1 q20 :) :); have q38 := (fun (q36 : Tropic.Good q6 true true q3) => have q37 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q19) q36 :);
                                         (Tropic.Step.cmp_z _ _ _ _ q21 q37 :) :); have q40 := (fun (q31 : ¬Tropic.Cmp q6 q22 q3 (Tropic.Op.sub q6 q3 q9)) => have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 11 4))) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q31) :); have q35 := (Tropic.Lin.plus _ _ _ _ _
                                         (@Tropic.Lin.ofZero q6 q10 _ q3 _ q12) _ q34 :); (Tropic.Lin.finish q6 q10 true q3 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q10 1 q3 11 rfl rfl) (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q35 0 (@Tropic.checked q6 q10 _ 11 rfl rfl) q38 :) :); have q41 := (Tropic.Step.cmp_link _ _ _ _
                                         (Classical.byContradiction q40) (@Tropic.Step.cmp_z q6 _ q3 q7 q21) :); have q42 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 q3 (x - b)) true (Tropic.Op.maxComp q6 q9 (x - b) q41) :);
                                         have q43 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ (@Tropic.spot_intro q6 q10 7 _ 11 rfl rfl) q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 6)) q30 (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 11 7))) q43 :); have q46 := (fun (q26 : ¬Tropic.Cmp q6 q22 q3 x) => have q28 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q10 2 x 11 rfl rfl) q26 :);
                                         have q29 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q27) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q28 :); (Tropic.Lin.finish q6 q10 true q3 true (Tropic.Pack.spot
                                         (Nat.pow 11 1)) (Tropic.spot_intro q6 q10 1 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot
                                         (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q44) 0 (@Tropic.checked q6 q10 _ 11 rfl rfl) q38 :) :); have q47 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46)
                                         (@Tropic.Step.cmp_z q6 _ q3 q7 q21) :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q10 2 x 11 rfl rfl) _ _ (Tropic.spot_intro q6 q10 0 q7 11 rfl rfl) (@And.right _ _ hx) q47
                                         (@Tropic.Mag.rootMark q6 _) :); have q49 := (Tropic.Mag.plus _ _ _ _ q48 _ (@Tropic.Mag.weak q6 q10 _ q22 q3 _ (Tropic.spot_intro q6 q10 1 q3 11 rfl rfl) x _ (Tropic.spot_intro q6 q10 2 x 11 rfl rfl)
                                         (Classical.byContradiction q46) (@Tropic.Step.cmp_z q6 _ q3 q7 q21) (@Tropic.Mag.twoMark q6 _)) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _
                                         (@Tropic.spot_intro _ _ 1 q3 11 rfl rfl) q21 q25 _ q49 (@Tropic.checked q6 q10 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :)
                                       exact Classical.byContradiction q51)
  have add : b+y =ₐ[z.sharp.v] x := by unfold y; (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 := z.toSettings
                                                  let q3 := Scale.v q2.sharp
                                                  let q4 := max 0 (x - b)
                                                  have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                  let q8 := Tropic.Op.sub q7 q4 (x - b)
                                                  let q9 := Tropic.Step.one q7
                                                  let q10 := b + q4 - x
                                                  let q11 : (Tropic.Basis q7) := { base := 21, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => max (b - x) 0) (Tropic.fork q7 1 (fun h => q9) fun h => q10))
                                                                                     (Tropic.fork q7 3 (fun h => q8) (Tropic.fork q7 4 (fun h => x - b) fun h => b))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => x) (Tropic.fork q7 7
                                                    (fun h => Tropic.Op.sub q7 q4 (Tropic.Step.zero q7)) fun h => Tropic.Step.zero q7)) (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q4) fun h => b - x) (Tropic.fork q7 11 (fun h =>
                                                    Tropic.Op.sub q7 (max (b - x) 0) (b - x)) fun h => b + q4))) }
                                                  have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q11 10 (b - x) 21 rfl rfl) _ _ (Tropic.spot_intro q7 q11 6 x 21 rfl rfl) _ _ (Tropic.spot_intro q7 q11 5 b 21 rfl rfl)
                                                    (Tropic.Op.subRow q7 b x)
                                                  have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q11 _ _ (@Tropic.spot_intro q7 q11 11 _ 21 rfl rfl) _ _ (Tropic.spot_intro q7 q11 10 (b - x) 21 rfl rfl) _ _
                                                    (@Tropic.spot_intro q7 q11 0 _ 21 rfl rfl) (@Tropic.Op.subRow q7 _ _))
                                                  have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ q8 _ (@Tropic.spot_intro q7 _ 3 q8 21 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 4 _ 21 rfl rfl) q4 _
                                                    (@Tropic.spot_intro q7 _ 9 q4 21 rfl rfl) (@Tropic.Op.subRow q7 q4 _))) _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
                                                  have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 4 _ 21 rfl rfl) b _ (@Tropic.spot_intro q7 _ 5 b 21 rfl rfl) x _
                                                    (@Tropic.spot_intro q7 _ 6 x 21 rfl rfl) (@Tropic.Op.subRow q7 x b)) _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 7 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 8 _ 21 rfl rfl) q4 _
                                                    (@Tropic.spot_intro q7 _ 9 q4 21 rfl rfl) (@Tropic.Op.subRow q7 q4 _))) _ q14
                                                  have q16 := Tropic.spot_intro q7 q11 8 (Tropic.Step.zero q7) 21 rfl rfl
                                                  have q17 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q7)
                                                  have q18 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ q16 (Tropic.Step.of_zero _ _ true q17)
                                                  have q19 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q15) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q18
                                                  have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q11 4 (x - b) 21 rfl rfl) _ _ (Tropic.spot_intro q7 q11 5 b 21 rfl rfl) _ _ (Tropic.spot_intro q7 q11 6 x 21 rfl rfl)
                                                    (Tropic.Op.subRow q7 x b)
                                                  have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 q8 _ (@Tropic.spot_intro q7 q11 3 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q11 4
                                                    (x - b) 21 rfl rfl) q4 _ (@Tropic.spot_intro q7 q11 9 q4 21 rfl rfl) (@Tropic.Op.subRow q7 q4 _)))
                                                  have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q11 2 q10 21 rfl rfl) _ _ (Tropic.spot_intro q7 q11 6 x 21 rfl rfl) _ _ (Tropic.spot_intro q7 q11 12 (b + q4) 21 rfl rfl)
                                                    (Tropic.Op.subRow q7 (b + q4) x)
                                                  have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 b _ (Tropic.spot_intro q7 q11 5 b 21 rfl rfl) q4 _ (@Tropic.spot_intro q7 q11 9 q4 21 rfl rfl) _ _
                                                    (@Tropic.spot_intro q7 q11 12 _ 21 rfl rfl) rfl)) _ q23
                                                  have q25 := Tropic.Lin.ofZero _ _ false q10 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q24)
                                                  have q31 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.h) (Scale.v q2.G) q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                                  have q32 := Tropic.Step.cmp_link q7 q3 (Scale.v q2.G) q9 (@And.right _ _ (@And.right _ _ (@Settings.on_G q2))) (Tropic.Step.cmp_z _ _ _ _ q31)
                                                  have q38 := Tropic.spot_intro q7 q11 0 (max (b - x) 0) 21 rfl rfl
                                                  have q39 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q7 q11 11 _ 21 rfl rfl) (Tropic.Op.maxX q7 (b - x) (Tropic.Step.zero q7))
                                                  let q54 := Tropic.Step.two q7
                                                  have q60 := Tropic.checked q7 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4))
                                                    (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3))
                                                    (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
                                                    (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12)))))) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                    (Nat.pow 21 2)) 1))) 21 rfl rfl
                                                  have q65 := @Iff.mp _ (¬Tropic.Cmp q7 q3 q9 (max (b - x) 0)) (@Iff.refl _) bx
                                                  have q66 := Tropic.checked q7 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))))) 21 rfl rfl
                                                  have q68 := fun (q1 : ¬AlmostEq q3 (b + q4) x) => have q30 := (fun (q29 : ¬Tropic.Cmp q7 q3 q9 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q33 := (Tropic.Step.cmp_link _ _ _ _
                                                    (Classical.byContradiction q30) q32 :); have q35 := (fun (q20 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q4 (Tropic.Step.zero q7))) => have q26 := (Tropic.Op.maxComp q7
                                                    (Tropic.Step.zero q7) (x - b) q20 :); have q27 := (Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q7 q11 3 q8 21 rfl rfl) q26 :); have q28 := (Tropic.Lin.plus _ _ _ _ _ q25
                                                    (Tropic.Pack.spot (Nat.pow 21 3)) q27 :); (Tropic.Lin.finish q7 q11 false q10 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q7 q11 2 q10 21 rfl rfl) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 21 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 21 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 21 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 21 12)))))) (Tropic.Pack.spot (Nat.pow 21 3))) q28 0 (@Tropic.checked q7 q11 _ 21 rfl rfl) q33 :) :); have q36 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q35) :);
                                                    have q37 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q7 q11 7 _ 21 rfl rfl) q36 :); have q47 := (fun (q42 : Tropic.Good q7 true true q8) =>
                                                    have q43 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q7 (Tropic.Step.zero q7) (x - b)) q42 :); have q44 := (Tropic.Lin.ofGood _ _ false q10 false _ _
                                                    (Tropic.spot_intro q7 q11 3 q8 21 rfl rfl) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ _ q25 (Tropic.Pack.spot (Nat.pow 21 3)) q44 :); (Tropic.Lin.finish q7 q11 false q10 false
                                                    (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q7 q11 2 q10 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12)))))) (Tropic.Pack.spot (Nat.pow 21 3))) q45 0
                                                    (@Tropic.checked q7 q11 _ 21 rfl rfl) q33 :) :); have q49 := (fun (q5 : ¬Tropic.Promo q7 true q8 (max (b - x) 0)) => have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q38 q5) (Tropic.Pack.spot (Nat.pow 21 11)) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 21 7))) q37 _ q40 :); (Tropic.Lin.finish q7 q11 true q8 true (Tropic.Pack.spot (Nat.pow 21 3)) (@Tropic.spot_intro q7 _ 3 q8 21 rfl rfl) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 21 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 21 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 21 0)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.plus
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.spot (Nat.pow 21 11))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q41) 0 (@Tropic.checked q7 q11 _ 21 rfl rfl) q47 :) :);
                                                    have q50 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q49) :); have q53 := (fun (q51 : Tropic.Good q7 false false q8) => Tropic.Lin.finish q7 q11 false q10 false
                                                    (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q7 q11 2 q10 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12)))))) (Tropic.Pack.spot (Nat.pow 21 3))) (@Tropic.Lin.plus q7 q11 _ q10 _ q25 _
                                                    (@Tropic.Lin.ofGood q7 q11 _ q10 _ q8 _ (Tropic.spot_intro q7 q11 3 q8 21 rfl rfl) q51)) 0 (@Tropic.checked q7 q11 _ 21 rfl rfl) q33 :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _
                                                    (Tropic.spot_intro q7 q11 1 q9 21 rfl rfl) _ _ (Tropic.spot_intro q7 q11 2 q10 21 rfl rfl) (Classical.byContradiction q30) q32 (Tropic.Mag.rootMark q7 q3) :);
                                                    have q56 := (Tropic.Mag.weak _ _ _ q54 _ _ (Tropic.spot_intro q7 q11 3 q8 21 rfl rfl) _ _ q38 q50 q53 (Tropic.Mag.twoMark q7 q3) :); have q62 := (fun (q57 : ¬Tropic.Cmp q7 q54 q10 q8) =>
                                                    have q58 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q11 3 q8 21 rfl rfl) q57 :); have q59 := (Tropic.Lin.plus _ _ _ _ _ q25 (Tropic.Pack.spot
                                                    (Nat.pow 21 3)) q58 :); (Tropic.Lin.finish q7 q11 false q10 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q7 q11 2 q10 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))
                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))))
                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 21 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))))))
                                                    (Tropic.Pack.spot (Nat.pow 21 3))) q59 0 q60 q33 :) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q11 2 q10 21 rfl rfl) _ _ (Tropic.spot_intro q7 q11 3 q8 21 rfl rfl)
                                                    (Classical.byContradiction q62) q33 (Tropic.Mag.twoMark q7 q3) :); have q64 := (Tropic.Mag.plus _ _ _ _ q55 _ (Tropic.Mag.plus _ _ _ _ q56 _ q63) :);
                                                    have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (Tropic.spot_intro q7 q11 1 q9 21 rfl rfl) q65 (Tropic.Step.cmp_link _ q54 _ _ q50 q53) _ q64 q66 :); (Tropic.Mag.finish _ _ q67 :)
                                                  exact Classical.byContradiction q68)
  obtain ⟨cut,spl⟩ := u.cut_split hp hb hy hx add he

  intro K D E o c inboth
  obtain ⟨k,d⟩ := Sub.mem_inf.mp inboth
  obtain ⟨v,vArc,rfl⟩ := Hom.mem_image.mp ((u.ey_arc hs hp (x := x) rfl).ge k)
  have vu := u.arc hp slim s.a_pos s.b vArc
  have pv : v ∈ₕ (z.ey s p x).preimage (D ⊔ E) := Hom.mem_preimage.mpr d
  unfold D E at pv
  rw [z.ey_prefix_eq hs hp hx hb bx he hh g, Hom.mem_preimage,
    ← z.cut_arc hp hb hx bx s.a_pos,Hom.comp_apply,
    ((z.arc_on hp hx s.a_pos).proj s.b).fixed vArc] at pv
  let w := z.vy p b x 1 (z.cut p x b v)
  have wu := u.vy hp (hb.pass hx bx)
    (Hom.mem_image_of_mem _ (cut.le (Hom.mem_image_of_mem _ vu)))
  have diff := (z.bind U p x).sub_mem vu wu
  refine Sub.mem_sup.mpr ⟨_,Sub.mem_inf.mpr ⟨u.ey hs hp hx (Hom.mem_image_of_mem _ diff), ?_⟩,
    _, Sub.mem_inf.mpr ⟨u.ey hs hp hx (Hom.mem_image_of_mem _ wu),
      Hom.apply_mem_rollIm _ (Hom.apply_mem_rollIm _ pv)⟩, by simp⟩
  have n : v - w ∈ₕ (z.cut p x b).ker := by
    unfold w
    rw [Hom.mem_ker,Hom.apply_sub, ← Hom.comp_apply, z.cut_vy hp hb hx bx]
    simp
  obtain ⟨r,_,eq⟩ := Hom.mem_image.mp (spl.le (Sub.mem_inf.mpr ⟨diff,n⟩))
  rw [← eq, ← Hom.comp_apply,z.ey_vy hs hp (z.pass_power hy hx (by (set_option backward.isDefEq.respectTransparency false in
                                                                    let q2 := z.toSettings
                                                                    let q3 := Scale.v q2.sharp
                                                                    let q4 := Params.fare z.toParams p (hnatCast e)
                                                                    let q5 := y + q4
                                                                    have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                    let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                    let q9 := Tropic.Step.two q8
                                                                    let q10 := q5 - x
                                                                    let q11 := max q10 0
                                                                    let q12 := Tropic.Step.one q8
                                                                    let q13 := Tropic.Op.sub q8 q11 q10
                                                                    let q14 : (Tropic.Basis q8) := { base := 23, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => b - q4) (Tropic.fork q8 1 (fun h => q12) fun h => q11))
                                                                                                       (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => y) fun h => hintCast (hnatCast e) * HPrime.log p / hnatCast q2.n) (Tropic.fork q8 5
                                                                                                       (fun h => q5) fun h => q10))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => x) (Tropic.fork q8 8 (fun h => q13) fun h => b))
                                                                      (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => b + y) fun h => b + y - x) (Tropic.fork q8 12 (fun h => Tropic.Op.sub q8 q11 (Tropic.Step.zero q8)) fun h =>
                                                                      Tropic.Step.zero q8))) }
                                                                    have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q14 6 q10 23 rfl rfl) _ _ (Tropic.spot_intro q8 q14 7 x 23 rfl rfl) _ _ (Tropic.spot_intro q8 q14 5 q5 23 rfl rfl)
                                                                      (Tropic.Op.subRow q8 q5 x)
                                                                    have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q14 8 q13 23 rfl rfl) _ _ (Tropic.spot_intro q8 q14 6 q10 23 rfl rfl) _ _
                                                                      (Tropic.spot_intro q8 q14 2 q11 23 rfl rfl) (Tropic.Op.subRow q8 q11 q10)
                                                                    have q17 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                                                    have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 _ _ (@Tropic.Lin.radd q8 _ y _ (@Tropic.spot_intro q8 _ 3 y 23 rfl rfl) _ _
                                                                      (@Tropic.spot_intro q8 _ 4 _ 23 rfl rfl) q5 _ (@Tropic.spot_intro q8 _ 5 q5 23 rfl rfl) rfl)) _ q17
                                                                    have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q14 9 b 23 rfl rfl) _ _ (Tropic.spot_intro q8 q14 3 y 23 rfl rfl) _ _ (Tropic.spot_intro q8 q14 10
                                                                      (b + y) 23 rfl rfl) rfl
                                                                    have q20 := Tropic.Lin.rzPlus _ _ _ q19 _ (@Tropic.Lin.rzNeg q8 q14 _ (@Tropic.Lin.radd q8 q14 _ _ (@Tropic.spot_intro q8 q14 11 _ 23 rfl rfl) x _
                                                                      (Tropic.spot_intro q8 q14 7 x 23 rfl rfl) _ _ (Tropic.spot_intro q8 q14 10 (b + y) 23 rfl rfl) (@Tropic.Op.subRow q8 _ x)))
                                                                    have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q14 _ _ (@Tropic.spot_intro q8 q14 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q14 4 _ 23 rfl rfl) b _
                                                                      (@Tropic.spot_intro q8 q14 9 b 23 rfl rfl) (@Tropic.Op.subRow q8 b _)) _ q20
                                                                    have q22 := Tropic.Lin.ofZero _ _ false q11 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q21)
                                                                    have q26 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v (Params.bigger z.toParams)) q2.bar q12) (@Iff.refl _) (@And.right _ _ (@Params.gaps_bigger _))
                                                                    have q27 := Tropic.Step.cmp_link q8 (Scale.v q2.r) q2.bar q12 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q26)
                                                                    have q30 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q8 q14 _ (@Tropic.Lin.radd q8 q14 _ _ (@Tropic.spot_intro q8 q14 12 _ 23 rfl rfl) _ _
                                                                      (@Tropic.spot_intro q8 q14 13 _ 23 rfl rfl) q11 _ (Tropic.spot_intro q8 q14 2 q11 23 rfl rfl) (@Tropic.Op.subRow q8 q11 _)))
                                                                    have q31 := Tropic.spot_intro q8 q14 13 (Tropic.Step.zero q8) 23 rfl rfl
                                                                    have q32 := Tropic.Lin.ofGood _ _ false q11 false _ _ q31 rfl
                                                                    have q42 := Tropic.spot_intro q8 q14 11 (b + y - x) 23 rfl rfl
                                                                    have q51 := @Iff.mp _ (¬Tropic.Cmp q8 q3 q12 (b - q4)) (@Iff.refl _) he
                                                                    have q54 := Tropic.checked q8 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                      (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
                                                                    have q56 := fun (q1 : ¬AlmostLE q3 q5 x) => have q25 := (fun (q24 : ¬Tropic.Cmp q8 q3 q12 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q24) :);
                                                                      have q28 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) q27 :); have q37 := (fun (q29 : ¬Tropic.Good q8 false false q13) =>
                                                                      have q33 := (Tropic.Op.maxComp q8 q10 (Tropic.Step.zero q8) q29 :); have q34 := (Tropic.Lin.ofGood _ _ false q11 false _ _
                                                                      (@Tropic.spot_intro q8 q14 12 _ 23 rfl rfl) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 13)) q32 (Tropic.Pack.spot (Nat.pow 23 12)) q34 :);
                                                                      (Tropic.Lin.finish q8 q14 false q11 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q8 q14 2 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q35) 0
                                                                      (@Tropic.checked q8 q14 _ 23 rfl rfl) q28 :) :); have q39 := (fun (q23 : Tropic.Cmp q8 q9 q11 q13) => Tropic.Step.cmp_link _ _ _ _ q23 q28
                                                                      (Classical.byContradiction q37) :); have q40 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q14 8 q13 23 rfl rfl) q39 :);
                                                                      have q41 := (Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.spot (Nat.pow 23 8)) q40 :); have q45 := (fun (q43 : Tropic.Cmp q8 q9 q11 (b + y - x)) =>
                                                                      have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ q42 _ _ (Tropic.spot_intro q8 q14 1 q12 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) add) (Tropic.Step.cmp_link _ _ _ _ q43 q28) _
                                                                      (@Tropic.Mag.plus q8 q14 q3 _ (@Tropic.Mag.weak q8 q14 q3 q3 q12 _ (Tropic.spot_intro q8 q14 1 q12 23 rfl rfl) q11 _ (Tropic.spot_intro q8 q14 2 q11 23 rfl rfl)
                                                                      (Classical.byContradiction q25) q27 (@Tropic.Mag.rootMark q8 q3)) _ (@Tropic.Mag.weak q8 q14 q3 q9 q11 _ (Tropic.spot_intro q8 q14 2 q11 23 rfl rfl) _ _ q42 q43 q28
                                                                      (@Tropic.Mag.twoMark q8 q3))) (@Tropic.checked q8 q14 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q44 :) :); have q49 := (fun (q6 : ¬Tropic.Cmp q8 q9 q11 (b - q4)) =>
                                                                      have q46 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (@Tropic.spot_intro q8 q14 0 _ 23 rfl rfl) q6 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 23 0))) q46 (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q42 q45) :); (Tropic.Lin.finish q8 q14 false q11 false
                                                                      (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro q8 _ 2 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 23 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 23 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 4)))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot
                                                                      (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11))
                                                                      (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))))) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q47) 0 (@Tropic.checked q8 q14 _ 23 rfl rfl) q28 :) :);
                                                                      have q50 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q28 :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q14 1 q12 23 rfl rfl) _ _
                                                                      (Tropic.spot_intro q8 q14 2 q11 23 rfl rfl) (Classical.byContradiction q25) q27 (Tropic.Mag.rootMark q8 q3) :); have q53 := (Tropic.Mag.plus _ _ _ _ q52 _
                                                                      (@Tropic.Mag.weak q8 q14 q3 q9 q11 _ (Tropic.spot_intro q8 q14 2 q11 23 rfl rfl) _ _ (Tropic.spot_intro q8 q14 0 (b - q4) 23 rfl rfl) (Classical.byContradiction q49) q28
                                                                      (@Tropic.Mag.twoMark q8 q3)) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q14 0 (b - q4) 23 rfl rfl) _ _
                                                                      (Tropic.spot_intro q8 q14 1 q12 23 rfl rfl) q51 q50 _ q53 q54 :); (Tropic.Mag.finish _ _ q55 :)
                                                                    exact Classical.byContradiction q56))),Hom.comp_apply]
  exact Hom.mem_range.mpr ⟨_,rfl⟩

end Sync
end OAI.NumberTheory.RankCircuits.Square
