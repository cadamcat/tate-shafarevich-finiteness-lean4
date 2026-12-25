-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Rebase.Joint

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open OAI.NumberTheory.RankCircuits.HX.Obj

namespace Plates
variable (z : Plates true) [Rooted z]
variable {s t p k} (h : z.Pairing s t p k)
include h

theorem res_lo_ker {r w} (lr : r ≤ s) (lw : w ≤ t) (hr : z.Pairing r w p k) :
    (z.resY s r p .canon).image (z.lo s t p).ker ≤ (z.lo r w p).ker := by
  rw [Hom.image_le]
  intro _ x hx
  rw [Hom.mem_preimage,Hom.mem_ker,← Hom.comp_apply,
    ← (z.focus_comm h lr lw hr).1,Hom.comp_apply,Hom.mem_ker.mp hx,Hom.apply_zero]

end Plates

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {s t p k} (h : z.Pairing s t p k)
include u h

theorem res_lo {w} (lw : w ≤ s) (hw : z.Pairing w t p k) :
    (z.resY s w p .canon).image (z.knot U s p .canon ⊓ (z.lo s t p).ker) =
      z.knot U w p .canon ⊓ (z.lo w t p).ker := by
  apply le_antisymm
  · exact le_inf
      ((Hom.image_mono _ inf_le_left).trans (u.res_canon h.low h.has lw).le)
      ((Hom.image_mono _ inf_le_right).trans (z.res_lo_ker h lw le_rfl hw))
  intro _ y hy
  obtain ⟨my,ky⟩ := Sub.mem_inf.mp hy
  let x := (w.t+t.t)*p.log
  have hx : z.Slim x := by unfold x; (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := z.toParams
                                      let q3 := Slot.t w + Slot.t t
                                      let q4 := q3 * HPrime.log p
                                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                      have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      let q8 := Tropic.Op.inv q6 2
                                      let q9 := Params.ledge q2
                                      let q10 := Tropic.Op.sub q6 q4 q9
                                      let q11 := Tropic.Step.one q6
                                      let q12 := Tropic.Op.sub q6 q9 q11
                                      let q13 := Params.slotCap q2
                                      let q14 := Params.floorWide q2
                                      let q15 := Scale.v (Params.basic q2)
                                      let q16 : (Tropic.Basis q6) := { base := 17, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Slot.t w) fun h => Slot.t t) (Tropic.fork q6 2 (fun h => q3)
                                                                         (Tropic.fork q6 3 (fun h => 1 / 2) fun h => q8))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Op.sub q6 (1 / 2) (HPrime.log p)) fun h => HPrime.log p)
                                                                         (Tropic.fork q6 7 (fun h => q10) (Tropic.fork q6 8 (fun h => q9) fun h => q4)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q11) fun h => q12)
                                        (Tropic.fork q6 12 (fun h => Tropic.Op.sub q6 (Slot.t w) q13) (Tropic.fork q6 13 (fun h => q13) fun h => Tropic.Op.sub q6 (Slot.t t) q13))) (Tropic.fork q6 16 (Tropic.fork q6 15 (fun h =>
                                        Tropic.Step.cost q6 q13) fun h => q14) (Tropic.fork q6 17 (fun h => Tropic.Step.cost q6 q14) (Tropic.fork q6 18 (fun h => q15) fun h => Tropic.Step.cost q6 q15)))) }
                                      have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 0 (Slot.t w) 17 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 (Slot.t t) 17 rfl rfl) _ _ (Tropic.spot_intro q6 q16 2 q3 17 rfl rfl) (@Eq.refl
                                        (NSA.Obj.El (fixed ℝ)) q3)
                                      have q18 := Tropic.Lin.ofZero _ _ true (Slot.t w) _ (Tropic.Lin.rzNeg _ _ _ q17)
                                      have q20 := Tropic.Op.ltNot q6 (Tropic.Step.zero q6) (Slot.t t)
                                      have q22 := fun (q19 : ¬Tropic.Good q6 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q6 true true (Slot.t t)) q20 (Slot.t_pos t) (Tropic.Step.sign_cover _ _ q19)
                                      have q23 := Tropic.Lin.ofGood _ _ _ (Slot.t w) _ _ _ (Tropic.spot_intro q6 q16 1 (Slot.t t) 17 rfl rfl) (Classical.byContradiction q22)
                                      have q27 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q6 q11 2) (Tropic.Op.oneRow q6)
                                      have q28 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q16 3 (1 / 2) 17 rfl rfl) _ _ (Tropic.spot_intro q6 q16 4 q8 17 rfl rfl) _ _ q27
                                      have q29 := Tropic.Lin.rzPlus _ _ _ q28 _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 5 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 6 _ 17 rfl rfl) _ _ (Tropic.spot_intro q6 q16 3
                                        (1 / 2) 17 rfl rfl) (@Tropic.Op.subRow q6 _ _))
                                      have q30 := Tropic.spot_intro q6 q16 6 (HPrime.log p) 17 rfl rfl
                                      have q31 := Tropic.spot_intro q6 q16 5 (Tropic.Op.sub q6 (1 / 2) (HPrime.log p)) 17 rfl rfl
                                      have q32 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q6 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                      have q35 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                      have q37 := fun (q26 : ¬Tropic.Promo q6 true q8 (HPrime.log p)) => have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q30 q26)
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q31 q32) :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q29) _ q33 :);
                                        (Tropic.Lin.finish q6 q16 true q8 true (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.spot_intro q6 q16 4 q8 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                           (Tropic.Pack.spot (Nat.pow 17 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 4)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5))
                                           (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 17 5))))) q34 0 (@Tropic.checked q6 q16 _ 17 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q35) :)
                                      have q39 := fun (q25 : ¬Tropic.Good q6 true false (HPrime.log p)) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q37) (Tropic.Step.sign_cover _ _ q25)
                                      have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.rscale q6 q16 q8 _ (Tropic.spot_intro q6 q16 4 q8 17 rfl rfl) q11 _ (@Tropic.spot_intro q6 q16 10 q11 17 rfl rfl) 2 1 q35)) _
                                        (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 q12 _ (Tropic.spot_intro q6 q16 11 q12 17 rfl rfl) q11 _ (@Tropic.spot_intro q6 q16 10 q11 17 rfl rfl) q9 _
                                        (@Tropic.spot_intro q6 q16 8 q9 17 rfl rfl) (@Tropic.Op.subRow q6 q9 q11)))
                                      have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 q10 _ (@Tropic.spot_intro q6 q16 7 q10 17 rfl rfl) q9 _ (@Tropic.spot_intro q6 q16 8 q9 17 rfl rfl) q4 _
                                        (@Tropic.spot_intro q6 q16 9 q4 17 rfl rfl) (@Tropic.Op.subRow q6 q4 q9))) _ q42
                                      have q45 := And.left (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
                                      have q46 := @Iff.mp _ (¬Tropic.Cmp q6 q15 q9 q11) (@Iff.refl _) q45
                                      let q47 := Tropic.Step.two q6
                                      let q48 := q2.toSettings
                                      have q49 := @Iff.mp _ (¬Tropic.Cmp q6 q47 (Scale.v q48.G) q11) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                      have q50 := Tropic.Step.cmp_link q6 (Scale.v q48.sharp) (Scale.v q48.G) q11 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q49)
                                      have q54 := fun (q51 : Tropic.Good q6 false false q12) => have q52 := (@Iff.mpr _ (Tropic.Good q6 true true q12) (Tropic.Op.leSub q6 q9 q11) (Tropic.Step.of_zero _ _ true q51) :);
                                        (@Iff.mp (1 < q9) _ (Tropic.Op.ltNot q6 q11 q9) (And.left (Params.ledge_gaps q2)) q52 :)
                                      let q57 := Scale.v q48.u
                                      have q59 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q15 q13) q14) q57)
                                      have q60 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q59)
                                      have q61 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q16 15 _ 17 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q60)
                                      have q62 := @Iff.mp _ (¬Tropic.Cmp q6 q57 q13 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                      have q63 := Tropic.spot_intro q6 q16 15 (Tropic.Step.cost q6 q13) 17 rfl rfl
                                      have q64 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q15 q13) q14) q57)
                                      have q65 := Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q6 q16 13 q13 17 rfl rfl) _ _ q63 (Tropic.Step.cost_lb q6 q13) (Tropic.Step.cmp_z _ _ _ _ q62) q64
                                      have q67 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q37)
                                      have q70 := fun (q68 : Tropic.Good q6 false false q8) => Tropic.Op.scalePos _ _ _ _ q35 (Tropic.Step.of_zero _ _ true q68)
                                      have q71 := Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ (Tropic.spot_intro q6 q16 10 q11 17 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q48 p) (@Params.Pairing.has q2 w t p k hw))
                                        (Tropic.Step.cmp_link _ q47 _ _ q67 q70) (@Tropic.Mag.rightMark q6 _ _ q57 q59)
                                      have q74 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q15 q57) q13) q14)
                                      have q75 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q74)
                                      have q76 := Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ (Tropic.spot_intro q6 q16 10 q11 17 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q48 p) (@Params.Pairing.has q2 w t p k hw))
                                        (Tropic.Step.cmp_link _ q47 _ _ q67 q70) (Tropic.Mag.rightMark _ _ _ _ q75)
                                      have q79 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q16 _ _ (@Tropic.Mag.ofOne q6 q16 _ (Tropic.spot_intro q6 q16 10 q11 17 rfl rfl))) _ (@Tropic.Mag.plus q6 q16 _ _
                                        (@Tropic.Mag.marked q6 q16 _ q13 _ q63 (@Tropic.Mag.rightMark q6 _ _ q13 (Tropic.Mag.leftMark _ _ _ _ q74))) _ (@Tropic.Mag.weak q6 q16 _ q47 q13 _ (Tropic.spot_intro q6 q16 13 q13 17 rfl rfl) _ _ q63
                                        (Tropic.Step.cost_lb q6 q13) (Tropic.Step.cmp_z _ _ _ _ q62) (@Tropic.Mag.twoMark q6 _)))
                                      have q80 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 10 q11 17 rfl rfl) _ _ (Tropic.spot_intro q6 q16 13 q13 17 rfl rfl) q62 q50 _ q79 (@Tropic.checked q6 q16 _ 17 rfl rfl)
                                      have q81 := @Iff.mp _ (¬Tropic.Cmp q6 q13 q14 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                      have q82 := @Iff.mp _ (¬Tropic.Cmp q6 q57 q14 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                      have q83 := Tropic.spot_intro q6 q16 17 (Tropic.Step.cost q6 q14) 17 rfl rfl
                                      have q84 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q15 q57) q13) q14)
                                      have q85 := Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q6 q16 16 q14 17 rfl rfl) _ _ q83 (Tropic.Step.cost_lb q6 q14) (Tropic.Step.cmp_z _ _ _ _ q82) q84
                                      have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q16 _ q14 _ (@Tropic.spot_intro q6 q16 17 _ 17 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q14 q74)) _ q85
                                      have q87 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q16 _ _ (@Tropic.Mag.ofOne q6 q16 _ (Tropic.spot_intro q6 q16 10 q11 17 rfl rfl))) _ q86
                                      have q88 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 10 q11 17 rfl rfl) _ _ (Tropic.spot_intro q6 q16 16 q14 17 rfl rfl) q81 q50 _ q87 (@Tropic.checked q6 q16 _ 17 rfl rfl)
                                      have q90 := @Iff.mp _ (¬Tropic.Cmp q6 q57 q15 q11) (@Iff.refl _) (@And.left _ _ (@Params.gaps_basic q2))
                                      have q91 := Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q6 q16 18 q15 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 19 _ 17 rfl rfl) (Tropic.Step.cost_lb q6 q15) (Tropic.Step.cmp_z _ _ _ _ q90) q84
                                      have q92 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q16 _ q15 _ (@Tropic.spot_intro q6 q16 19 _ 17 rfl rfl) (@Tropic.Mag.leftMark q6 _ q15 q57 q75)) _ q91
                                      have q93 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q16 _ _ (@Tropic.Mag.ofOne q6 q16 _ (Tropic.spot_intro q6 q16 10 q11 17 rfl rfl))) _ q92
                                      have q94 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 10 q11 17 rfl rfl) _ _ (Tropic.spot_intro q6 q16 18 q15 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _
                                        (Params.ledge_gaps q2)))) q50 _ q93 (@Tropic.checked q6 q16 _ 17 rfl rfl)
                                      have q96 := fun (q73 : Tropic.Cmp q6 q47 q9 q8) => have q77 := (Tropic.Mag.plus _ _ _ _ q76 _ (@Tropic.Mag.plus q6 q16 _ _ (@Tropic.Mag.weak q6 q16 _ q47 q8 _
                                        (Tropic.spot_intro q6 q16 4 q8 17 rfl rfl) _ _ q30 q67 q70 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q16 _ q47 q9 _ (Tropic.spot_intro q6 q16 8 q9 17 rfl rfl) q8 _
                                        (Tropic.spot_intro q6 q16 4 q8 17 rfl rfl) q73 (@Tropic.Step.cmp_z q6 q15 q9 q11 q46) (@Tropic.Mag.twoMark q6 _))) :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                        (Tropic.spot_intro q6 q16 10 q11 17 rfl rfl) _ _ (Tropic.spot_intro q6 q16 8 q9 17 rfl rfl) q46 q50 _ q77 (@Tropic.checked q6 q16 _ 17 rfl rfl) :); have q89 := (Tropic.Mag.joinOut _ _ _ _
                                        (Tropic.Mag.joinOut _ _ _ _ q78 q80) q88 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q89 q94) :)
                                      have q97 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q16 4 q8 17 rfl rfl) q96
                                      have q98 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 4)) q97 2
                                      have q103 := fun (q72 : ¬Tropic.Cmp q6 q47 q9 q12) => have q99 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q16 11 q12 17 rfl rfl) q72 :);
                                        have q100 := (Tropic.Lin.plus _ _ _ _ _ q98 (Tropic.Pack.spot (Nat.pow 17 11)) q99 :); have q101 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q16 _ q9 _ q42) _ q100 :);
                                        (Tropic.Lin.finish q6 q16 false q9 false (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.spot_intro q6 q16 8 q9 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 4)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 10)) 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                           (Nat.pow 17 4)) 2) (Tropic.Pack.spot (Nat.pow 17 11)))) q101 0 (@Tropic.checked q6 q16 _ 17 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q46) :)
                                      have q104 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 8 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q16 11 q12 17 rfl rfl) (Classical.byContradiction q103) (Tropic.Step.cmp_z _ _ _ _ q46) q64
                                      have q106 := Tropic.Lin.rzPlus _ _ _ q17 _ (@Tropic.Lin.rzPlus q6 q16 _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 12 _ 17 rfl rfl) q13 _ (Tropic.spot_intro q6 q16 13 q13 17 rfl rfl) _ _
                                        (Tropic.spot_intro q6 q16 0 (Slot.t w) 17 rfl rfl) (@Tropic.Op.subRow q6 _ q13)) _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 14 _ 17 rfl rfl) q13 _
                                        (Tropic.spot_intro q6 q16 13 q13 17 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 (Slot.t t) 17 rfl rfl) (@Tropic.Op.subRow q6 _ q13)))
                                      have q110 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t w) q13)) (Tropic.Op.leSub q6 (Slot.t w) q13) (@And.right _ _ (@And.right _ _ (@Params.Pairing.low q2 w t p k hw)))
                                      have q111 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (@Tropic.spot_intro q6 q16 12 _ 17 rfl rfl) q110
                                      have q112 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t t) q13)) (Tropic.Op.leSub q6 (Slot.t t) q13) (@And.right _ _ (@And.right _ _ (@Params.Pairing.high q2 w t p k hw)))
                                      have q113 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (@Tropic.spot_intro q6 q16 14 _ 17 rfl rfl) q112
                                      have q114 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12))) q111 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 14))) q113
                                      have q129 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q16 _ _ (@Tropic.Mag.ofOne q6 q16 _ (Tropic.spot_intro q6 q16 10 q11 17 rfl rfl))) _ (@Tropic.Mag.plus q6 q16 _ _
                                        (@Tropic.Mag.marked q6 q16 _ q14 _ q83 (@Tropic.Mag.rightMark q6 _ _ q14 (Tropic.Mag.leftMark _ _ _ _ q59))) _ (@Tropic.Mag.weak q6 q16 _ q47 q14 _ (Tropic.spot_intro q6 q16 16 q14 17 rfl rfl) _ _ q83
                                        (Tropic.Step.cost_lb q6 q14) (Tropic.Step.cmp_z _ _ _ _ q82) q64))
                                      have q130 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 10 q11 17 rfl rfl) _ _ (Tropic.spot_intro q6 q16 16 q14 17 rfl rfl) q81 q50 _ q129 (@Tropic.checked q6 q16 _ 17 rfl rfl)
                                      have q131 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q16 _ _ (@Tropic.Mag.ofOne q6 q16 _ (Tropic.spot_intro q6 q16 10 q11 17 rfl rfl))) _ (@Tropic.Mag.plus q6 q16 _ _
                                        (@Tropic.Mag.marked q6 q16 _ q15 _ (@Tropic.spot_intro q6 q16 19 _ 17 rfl rfl) (@Tropic.Mag.leftMark q6 _ q15 q13 q60)) _ (@Tropic.Mag.weak q6 q16 _ q47 q15 _
                                        (Tropic.spot_intro q6 q16 18 q15 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 19 _ 17 rfl rfl) (Tropic.Step.cost_lb q6 q15) (Tropic.Step.cmp_z _ _ _ _ q90) q64))
                                      have q132 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 10 q11 17 rfl rfl) _ _ (Tropic.spot_intro q6 q16 18 q15 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _
                                        (Params.ledge_gaps q2)))) q50 _ q131 (@Tropic.checked q6 q16 _ 17 rfl rfl)
                                      have q134 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 10 q11 17 rfl rfl) _ _ (Tropic.spot_intro q6 q16 13 q13 17 rfl rfl) q62 q50 _ (@Tropic.Mag.plus q6 q16 _ _
                                        (@Tropic.Mag.ofUnit q6 q16 _ _ (@Tropic.Mag.ofOne q6 q16 _ (Tropic.spot_intro q6 q16 10 q11 17 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q61 _ q65)) (@Tropic.checked q6 q16 _ 17 rfl rfl)
                                      have q136 := fun (q44 : Tropic.Promo q6 true q12 q4) => have q55 := (Tropic.Step.cmp_link _ q47 _ _ (Tropic.Step.promo_cmp _ _ _ _ q44) q54 :); have q56 := (Tropic.Mag.ofMul _ _ _ _
                                        (Tropic.spot_intro q6 q16 2 q3 17 rfl rfl) _ _ q30 _ _ (Tropic.spot_intro q6 q16 9 q4 17 rfl rfl) rfl q55 :); have q58 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6
                                        (Tropic.Mag.join q6 q15 q13) q14) q57) _ q56 :); have q66 := (Tropic.Mag.plus _ _ _ _ q58 _ (Tropic.Mag.plus _ _ _ _ q61 _ q65) :); have q117 := (fun (q115 : Tropic.Good q6 true true q3) =>
                                        have q116 := (Tropic.Step.prod_sign q6 q3 (HPrime.log p) q4 rfl true false q115 (Classical.byContradiction q39) :); (Tropic.Step.promo_sign _ _ _ _ q44 q116 :) :); have q119 := (fun
                                        (q105 : ¬Tropic.Promo q6 true q3 q13) => have q107 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q16 13 q13 17 rfl rfl) q105 :); have q108 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 17 13))) q107 2 :); have q109 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q106) _ q108 :); (Tropic.Lin.finish q6 q16 true q3 true (Tropic.Pack.spot
                                        (Nat.pow 17 2)) (Tropic.spot_intro q6 q16 2 q3 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot
                                        (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.Pack.spot (Nat.pow 17 13)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 14)) (Tropic.Pack.spot (Nat.pow 17 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 17 1)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12))) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 17 14))))) (Tropic.Lin.plus _ _ _ _ _ q109 _ q114) 0 (@Tropic.checked q6 q16 _ 17 rfl rfl) q117 :) :); have q120 := (Tropic.Step.promo_cmp _ _ _ _
                                        (Classical.byContradiction q119) :); have q124 := (fun (q121 : Tropic.Good q6 false false q3) => have q122 := (Tropic.Step.prod_left q6 q3 (HPrime.log p) q4 rfl q121 :);
                                        (Tropic.Step.cmp_link _ q47 _ _ (Tropic.Step.promo_cmp _ _ _ _ q44) q54 q122 :) :); have q125 := (Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q6 q16 2 q3 17 rfl rfl) _ _
                                        (Tropic.spot_intro q6 q16 13 q13 17 rfl rfl) q120 q124 q64 :); have q126 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q16 _ q47 q12 _ (Tropic.spot_intro q6 q16 11 q12 17 rfl rfl) q4 _
                                        (Tropic.spot_intro q6 q16 9 q4 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q44) q54 q64) _ q125 :); have q127 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q71 _ q104) _ q126 :);
                                        have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 10 q11 17 rfl rfl) _ _ (Tropic.spot_intro q6 q16 8 q9 17 rfl rfl) q46 q50 _ (Tropic.Mag.plus _ _ _ _ q66 _ q127)
                                        (@Tropic.checked q6 q16 _ 17 rfl rfl) :); have q133 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q128 q130) q132 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q133 q134) :)
                                      have q137 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q16 9 q4 17 rfl rfl) q136
                                      have q138 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q43) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))) q137
                                      have q142 := fun (q140 : ¬Tropic.Good q6 true false q8) => Tropic.Op.scalePos _ _ _ _ q35 (Tropic.Step.sign_cover _ _ q140)
                                      have q143 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q16 4 q8 17 rfl rfl) (Classical.byContradiction q142)
                                      have q144 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 4)) q143 2
                                      have q148 := fun (q146 : Tropic.Good q6 true true q12) => @Iff.mp (1 < q9) _ (Tropic.Op.ltNot q6 q11 q9) (And.left (Params.ledge_gaps q2)) (@Iff.mpr _ _ (Tropic.Op.leSub q6 q9 q11) q146)
                                      have q150 := fun (q41 : ¬Tropic.Promo q6 false q12 q10) => have q139 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q16 7 q10 17 rfl rfl) q41 :); have q145 := (Tropic.Lin.plus _ _ _ _
                                        (Tropic.Pack.spot (Nat.pow 17 7)) q139 _ q144 :); (Tropic.Lin.finish q6 q16 true q12 true (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.spot_intro q6 q16 11 q12 17 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot
                                                                                             (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                             (Tropic.Pack.spot (Nat.pow 17 4)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 10)) 1)))) (Tropic.Pack.swap
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 17 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.times
                                                                                             (Tropic.Pack.spot (Nat.pow 17 4)) 2))) (Tropic.Lin.plus _ _ _ _ _ q138 _ q145) 0 (@Tropic.checked q6 q16 _ 17 rfl rfl) q148 :)
                                      have q151 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q150)
                                      have q152 := @Iff.mpr _ (Tropic.Good q6 true true q10) (Tropic.Op.leSub q6 q4 q9) (Tropic.Step.sign_cover _ _ q151)
                                      have q157 := fun (q1 : ¬Params.Slim q2 q4) => have q153 := (fun (q24 : Tropic.Good q6 true false q3) => have q40 := (Tropic.Step.prod_sign q6 q3 (HPrime.log p) q4 rfl false false q24
                                        (Classical.byContradiction q39) :); (q1 (@And.intro (0 ≤ q4) _ q40 q152) :) :); have q154 := (Tropic.Lin.ofGood _ _ true (Slot.t w) true _ _ (Tropic.spot_intro q6 q16 2 q3 17 rfl rfl)
                                        (Tropic.Step.sign_cover _ _ q153) :); have q155 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 1)) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) q154 :);
                                        (Tropic.Lin.finish q6 q16 true (Slot.t w) true (Tropic.Pack.spot (Nat.pow 17 0)) (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q155) 0 (@Tropic.checked q6 q16 _ 17 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ _) (@Slot.t_pos w)) :)
                                      exact Classical.byContradiction q157)
  have width := z.slim_width hx
  have i : y.pair 0 ∈ₕ ((z.ey w p x).pair (z.ey t p x)).image (z.bind U p x) := by
    apply Hom.image_mono _ (u.arc h.has hx w.a_pos w.b)
    rw [u.joint hw rfl]
    simp [my,Hom.mem_ker.mp ky]
  obtain ⟨a,ma,e⟩ := Hom.mem_image.mp i
  have et : z.ey t p x a = 0 := by simpa using congrArg El.snd e
  refine Hom.mem_image.mpr ⟨_,Sub.mem_inf.mpr
    ⟨u.ey h.low h.has width (Hom.mem_image_of_mem _ ma),?_⟩,?_⟩
  · rw [Hom.mem_ker,← Hom.comp_apply,z.lo_ey h width, Hom.comp_apply,et,Hom.apply_zero]
  rw [← Hom.comp_apply,z.resY_ey h.low lw h.has width]
  simpa using congrArg El.fst e

theorem layer {w} (lw : w ≤ s) (hw : z.Pairing w t p k) :
    (z.knot U s p .canon).leak (z.lo s t p).ker -
      (z.knot U w p .canon).leak (z.lo w t p).ker =
    (z.knot U s p .canon ⊓ (z.resY s w p .canon).ker).leak (z.lo s t p).ker := by
  unfold Sub.leak
  rw [← u.res_lo h lw hw, ← u.res_canon h.low h.has lw,
    inf_assoc,inf_comm (z.resY s w p .canon).ker _,← inf_assoc]
  linarith [(z.resY s w p .canon).dim_inf_ker_add_image (z.knot U s p .canon),
    (z.resY s w p .canon).dim_inf_ker_add_image (z.knot U s p .canon ⊓ (z.lo s t p).ker)]

theorem free_layer {w} (lw : w ≤ s) (wi : w.I = s.I) :
    (z.knot U s p .canon ⊓ (z.resY s w p .canon).ker).Free z.B
      (z.mass U * z.G.res ((s.t - w.t) * t.ell)) := by
  have l := h.low
  have lw' := l.mono lw
  rw [← h.bands, show (s.t-w.t) * s.ell = s.mu-w.mu by
    unfold Slot.mu Slot.ell; rw [wi,sub_mul],
    Scale.res_sub (by (set_option backward.isDefEq.respectTransparency false in
                       let q2 := z.toParams
                       let q3 := q2.toSettings
                       let q4 := q3.G
                       have q5 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                       have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                       let q8 := Scale.v (Params.d q2)
                       let q9 := Tropic.Step.one q7
                       have q10 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q3.bar q9) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                       let q11 := Scale.v q3.r
                       have q12 := Tropic.Step.cmp_link q7 q11 q3.bar q9 (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q10)
                       let q14 := Tropic.Step.zero q7
                       have q16 := fun (q13 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q14 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q7
                         (Slot.t s) true q13)
                       let q18 := HB.ell (Slot.I s)
                       have q20 := fun (q17 : Tropic.Good q7 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 q14 q18) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q7 q18 true q17)
                       have q21 := Tropic.Step.prod_nz q7 (Slot.t s) q18 (Slot.t s * Slot.ell s) rfl q16 q20
                       let q22 := Params.slotCap q2
                       let q23 := Params.floorWide q2
                       let q24 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => Slot.t s * Slot.ell s) (Tropic.fork q7 2 (fun h => Slot.t s) fun h =>
                                                          q18)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q22) fun h => q22) (Tropic.fork q7 6 (fun h => q23) fun h => Tropic.Step.cost q7 q23))) (Tropic.fork q7 11
                         (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => q8) fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 10 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7
                         (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h => Tropic.Step.cost q7 (Scale.v q4)) (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (Slot.t s) q22) fun h => Tropic.Op.sub q7 q9 q18)))) }
                       have q25 := Tropic.spot_intro q7 q24 1 (Slot.t s * Slot.ell s) 13 rfl rfl
                       have q26 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Slot.t s * Slot.ell s)
                       have q27 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q24 2 (Slot.t s) 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 3 q18 13 rfl rfl) _ _ q25 q26 q21
                       have q28 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q4) q22) q23) q8) q11) (Scale.v q3.h)) _ q27
                       have q29 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q4) q22) q23) q8) q11) (Scale.v q3.h))
                       have q30 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q29)
                       have q31 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q30)
                       have q32 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q24 4 _ 13 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q31)
                       let q33 := Scale.v q3.u
                       have q34 := @Iff.mp _ (¬Tropic.Cmp q7 q33 q22 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                       let q35 := Tropic.Step.two q7
                       have q36 := Tropic.spot_intro q7 q24 4 (Tropic.Step.cost q7 q22) 13 rfl rfl
                       have q37 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q4) q22) q23) q8) q11) (Scale.v q3.h))
                       have q38 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q7 q24 5 q22 13 rfl rfl) _ _ q36 (Tropic.Step.cost_lb q7 q22) (Tropic.Step.cmp_z _ _ _ _ q34) q37
                       have q41 := Tropic.spot_intro q7 q24 15 (Tropic.Op.sub q7 (Slot.t s) q22) 13 rfl rfl
                       have q42 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Slot.t s) q22)) (Tropic.Op.leSub q7 (Slot.t s) q22) (@And.right _ _ (@And.right _ _ l))
                       have q46 := fun (q39 : ¬Tropic.Promo q7 true (Slot.t s) q22) => have q40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 5 q22 13 rfl rfl) q39 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 13 5))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q41 q42) :); have q44 := (Tropic.Lin.plus _ _ _ _ _
                         (@Tropic.Lin.ofZero q7 q24 _ _ _ (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 15 _ 13 rfl rfl) q22 _ (Tropic.spot_intro q7 q24 5 q22 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 2 (Slot.t s) 13 rfl rfl)
                         (@Tropic.Op.subRow q7 _ q22))) _ q43 :); (Tropic.Lin.finish q7 q24 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q7 q24 2 (Slot.t s) 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 15)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))))) q44 0 (@Tropic.checked q7 q24 _ 13 rfl rfl) (@Iff.mp _ _
                         (Tropic.Op.ltNot q7 q14 (Slot.t s)) (Slot.t_pos s)) :)
                       have q47 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q46)
                       have q48 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q7 q24 2 (Slot.t s) 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 q22 13 rfl rfl) q47 q16 q37
                       have q50 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 16 _ 13 rfl rfl) q18 _ (Tropic.spot_intro q7 q24 3 q18 13 rfl rfl) q9 _
                         (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) (@Tropic.Op.subRow q7 q9 q18)))
                       have q54 := fun (q52 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q9 q18)) => @Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q7 q18 q9) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q9 q18)
                         (@Tropic.Step.sign_cover q7 _ q52))
                       have q55 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q7 q24 16 _ 13 rfl rfl) (Classical.byContradiction q54)
                       have q58 := fun (q49 : ¬Tropic.Cmp q7 q35 q18 q9) => have q51 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) q49 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 13 0))) q51 (Tropic.Pack.spot (Nat.pow 13 16)) q55 :);
                         (Tropic.Lin.finish q7 q24 true q18 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q7 q24 3 q18 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 13 16)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot
                            (Nat.pow 13 16)))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q56) 0 (@Tropic.checked q7 q24 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q14 q18) (HB.ell_pos (Slot.I s))) :)
                       have q59 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 3 q18 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) (Classical.byContradiction q58) q20 q37
                       have q60 := Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.plus _ _ _ _ q48 _ q59)
                       have q61 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q28 _ q32) _ q60
                       have q62 := Tropic.checked q7 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                       have q64 := @Iff.mp _ (¬Tropic.Cmp q7 q22 q23 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                       have q65 := @Iff.mp _ (¬Tropic.Cmp q7 q33 q23 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                       have q66 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q7 q24 6 q23 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 7 _ 13 rfl rfl) (Tropic.Step.cost_lb q7 q23) (Tropic.Step.cmp_z _ _ _ _ q65) q37
                       have q67 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q24 _ q23 _ (@Tropic.spot_intro q7 q24 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q23 (Tropic.Mag.leftMark _ _ _ _ q30))) _ q66
                       have q68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q24 _ _ (@Tropic.Mag.ofOne q7 q24 _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl))) _ q67
                       have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 6 q23 13 rfl rfl) q64 q12 _ q68 (@Tropic.checked q7 q24 _ 13 rfl rfl)
                       have q70 := @Iff.mp _ (¬Tropic.Cmp q7 q23 q8 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                       have q71 := @Iff.mp _ (¬Tropic.Cmp q7 q33 q8 q9) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                       have q72 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q7 q24 8 q8 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 9 _ 13 rfl rfl) (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q71) q37
                       have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q24 _ q8 _ (@Tropic.spot_intro q7 q24 9 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q8 q30)) _ q72
                       have q74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q24 _ _ (@Tropic.Mag.ofOne q7 q24 _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl))) _ q73
                       have q75 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 8 q8 13 rfl rfl) q70 q12 _ q74 (@Tropic.checked q7 q24 _ 13 rfl rfl)
                       have q78 := @Iff.mp _ (¬Tropic.Cmp q7 q11 (Scale.v q3.h) q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q5))
                       have q79 := Tropic.Mag.weak _ _ _ q35 _ _ (@Tropic.spot_intro q7 q24 11 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 12 _ 13 rfl rfl) (@Tropic.Step.cost_lb q7 _) (Tropic.Step.cmp_z _ _ _ _ q78) q37
                       have q80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q24 _ _ _ (@Tropic.spot_intro q7 q24 12 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ q29)) _ q79
                       have q81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q24 _ _ (@Tropic.Mag.ofOne q7 q24 _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl))) _ q80
                       have q82 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 11 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q5))) q12 _ q81
                         (@Tropic.checked q7 q24 _ 13 rfl rfl)
                       have q83 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.h) (Scale.v q4) q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q5))
                       have q84 := Tropic.Mag.weak _ _ _ q35 _ _ (@Tropic.spot_intro q7 q24 13 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 14 _ 13 rfl rfl) (@Tropic.Step.cost_lb q7 _) (Tropic.Step.cmp_z _ _ _ _ q83) q37
                       have q85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q24 _ _ _ (@Tropic.spot_intro q7 q24 14 _ 13 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ q22 q31)) _ q84
                       have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q24 _ _ (@Tropic.Mag.ofOne q7 q24 _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl))) _ q85
                       have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 13 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q5))) q12 _ q86
                         (@Tropic.checked q7 q24 _ 13 rfl rfl)
                       have q89 := fun (q1 : ¬Scale.Mod q4 (Slot.mu s)) => have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) _ _ q25 q1 q12 _ q61 q62 :); have q76 := (Tropic.Mag.joinOut _ _ _ _
                         (Tropic.Mag.joinOut _ _ _ _ q63 q69) q75 :); have q77 := (Tropic.Mag.joinOut _ _ _ _ q76 (@Tropic.Mag.forceOut q7 q24 _ q8 q9 _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) _ _
                         (@Tropic.spot_intro q7 q24 10 _ 13 rfl rfl) q10 q12 _ (@Tropic.Mag.weak q7 q24 _ q11 _ _ (@Tropic.spot_intro q7 q24 10 _ 13 rfl rfl) q9 _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) (And.left q5)
                         (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.rightMark q7 _ _ q11 (Tropic.Mag.leftMark _ _ _ _ q29))) (@Tropic.checked q7 q24 _ 13 rfl rfl)) :); have q88 := (Tropic.Mag.joinOut _ _ _ _
                         (Tropic.Mag.joinOut _ _ _ _ q77 q82) q87 :); (Tropic.Mag.finish _ _ q88 :)
                       exact Classical.byContradiction q89)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                  let q2 := z.toParams
                                                                  let q3 := q2.toSettings
                                                                  let q4 := q3.G
                                                                  have q5 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                  have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                  let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                  let q8 := Scale.v (Params.d q2)
                                                                  let q9 := Tropic.Step.one q7
                                                                  have q10 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q3.bar q9) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                                                                  let q11 := Scale.v q3.r
                                                                  have q12 := Tropic.Step.cmp_link q7 q11 q3.bar q9 (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                  let q14 := Tropic.Step.zero q7
                                                                  have q16 := fun (q13 : Tropic.Good q7 false false (Slot.t w)) => @Iff.mp (0 < Slot.t w) (¬Tropic.Good q7 true true (Slot.t w)) (Tropic.Op.ltNot q7 q14 (Slot.t w))
                                                                    (Slot.t_pos w) (Tropic.Step.of_zero q7 (Slot.t w) true q13)
                                                                  let q18 := HB.ell (Slot.I w)
                                                                  have q20 := fun (q17 : Tropic.Good q7 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 q14 q18) (HB.ell_pos (Slot.I w))
                                                                    (Tropic.Step.of_zero q7 q18 true q17)
                                                                  have q21 := Tropic.Step.prod_nz q7 (Slot.t w) q18 (Slot.t w * Slot.ell w) rfl q16 q20
                                                                  let q22 := Params.slotCap q2
                                                                  let q23 := Params.floorWide q2
                                                                  let q24 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => Slot.t w * Slot.ell w)
                                                                                                     (Tropic.fork q7 2 (fun h => Slot.t w) fun h => q18)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q22) fun h => q22)
                                                                                                     (Tropic.fork q7 6 (fun h => q23) fun h => Tropic.Step.cost q7 q23))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => q8)
                                                                    fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 10 (fun h => q3.bar) fun h => Scale.v q3.h)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7
                                                                    (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q7 14 (fun h => Tropic.Step.cost q7 (Scale.v q4)) (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (Slot.t w) q22) fun h =>
                                                                    Tropic.Op.sub q7 q9 q18)))) }
                                                                  have q25 := Tropic.spot_intro q7 q24 1 (Slot.t w * Slot.ell w) 13 rfl rfl
                                                                  have q26 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Slot.t w * Slot.ell w)
                                                                  have q27 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q24 2 (Slot.t w) 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 3 q18 13 rfl rfl) _ _ q25 q26 q21
                                                                  have q28 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q4) q22) q23) q8) q11)
                                                                    (Scale.v q3.h)) _ q27
                                                                  have q29 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q4) q22) q23) q8) q11)
                                                                    (Scale.v q3.h))
                                                                  have q30 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q29)
                                                                  have q31 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q30)
                                                                  have q32 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q24 4 _ 13 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q31)
                                                                  let q33 := Scale.v q3.u
                                                                  have q34 := @Iff.mp _ (¬Tropic.Cmp q7 q33 q22 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                  let q35 := Tropic.Step.two q7
                                                                  have q36 := Tropic.spot_intro q7 q24 4 (Tropic.Step.cost q7 q22) 13 rfl rfl
                                                                  have q37 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q4) q22) q23) q8) q11)
                                                                    (Scale.v q3.h))
                                                                  have q38 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q7 q24 5 q22 13 rfl rfl) _ _ q36 (Tropic.Step.cost_lb q7 q22) (Tropic.Step.cmp_z _ _ _ _ q34) q37
                                                                  have q41 := Tropic.spot_intro q7 q24 15 (Tropic.Op.sub q7 (Slot.t w) q22) 13 rfl rfl
                                                                  have q42 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Slot.t w) q22)) (Tropic.Op.leSub q7 (Slot.t w) q22) (@And.right _ _ (@And.right _ _ lw'))
                                                                  have q46 := fun (q39 : ¬Tropic.Promo q7 true (Slot.t w) q22) => have q40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 5 q22 13 rfl rfl) q39 :);
                                                                    have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) (Tropic.Lin.ofGood _ _ _
                                                                    (Slot.t w) _ _ _ q41 q42) :); have q44 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q24 _ _ _ (@Tropic.Lin.radd q7 q24 _ _
                                                                    (@Tropic.spot_intro q7 q24 15 _ 13 rfl rfl) q22 _ (Tropic.spot_intro q7 q24 5 q22 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 2 (Slot.t w) 13 rfl rfl)
                                                                    (@Tropic.Op.subRow q7 _ q22))) _ q43 :); (Tropic.Lin.finish q7 q24 true (Slot.t w) true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q7 q24 2 (Slot.t w) 13 rfl rfl)
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 15)) (Tropic.Pack.spot (Nat.pow 13 5)))
                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))
                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))))) q44 0 (@Tropic.checked q7 q24 _ 13 rfl rfl) (@Iff.mp _ _
                                                                    (Tropic.Op.ltNot q7 q14 (Slot.t w)) (Slot.t_pos w)) :)
                                                                  have q47 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q46)
                                                                  have q48 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q7 q24 2 (Slot.t w) 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 q22 13 rfl rfl) q47 q16 q37
                                                                  have q50 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 16 _ 13 rfl rfl) q18 _
                                                                    (Tropic.spot_intro q7 q24 3 q18 13 rfl rfl) q9 _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) (@Tropic.Op.subRow q7 q9 q18)))
                                                                  have q54 := fun (q52 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q9 q18)) => @Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q7 q18 q9) (Slot.ell_lt w) (@Iff.mpr _ _
                                                                    (@Tropic.Op.leSub q7 q9 q18) (@Tropic.Step.sign_cover q7 _ q52))
                                                                  have q55 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q7 q24 16 _ 13 rfl rfl) (Classical.byContradiction q54)
                                                                  have q58 := fun (q49 : ¬Tropic.Cmp q7 q35 q18 q9) => have q51 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) q49 :);
                                                                    have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q51 (Tropic.Pack.spot (Nat.pow 13 16)) q55 :);
                                                                    (Tropic.Lin.finish q7 q24 true q18 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q7 q24 3 q18 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 16)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 16)))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q56) 0 (@Tropic.checked q7 q24 _ 13 rfl rfl)
                                                                       (@Iff.mp _ _ (Tropic.Op.ltNot q7 q14 q18) (HB.ell_pos (Slot.I w))) :)
                                                                  have q59 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 3 q18 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) (Classical.byContradiction q58) q20 q37
                                                                  have q60 := Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.plus _ _ _ _ q48 _ q59)
                                                                  have q61 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q28 _ q32) _ q60
                                                                  have q62 := Tropic.checked q7 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                                                                  have q64 := @Iff.mp _ (¬Tropic.Cmp q7 q22 q23 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                  have q65 := @Iff.mp _ (¬Tropic.Cmp q7 q33 q23 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                  have q66 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q7 q24 6 q23 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 7 _ 13 rfl rfl) (Tropic.Step.cost_lb q7 q23)
                                                                    (Tropic.Step.cmp_z _ _ _ _ q65) q37
                                                                  have q67 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q24 _ q23 _ (@Tropic.spot_intro q7 q24 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q23
                                                                    (Tropic.Mag.leftMark _ _ _ _ q30))) _ q66
                                                                  have q68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q24 _ _ (@Tropic.Mag.ofOne q7 q24 _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl))) _ q67
                                                                  have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 6 q23 13 rfl rfl) q64 q12 _ q68
                                                                    (@Tropic.checked q7 q24 _ 13 rfl rfl)
                                                                  have q70 := @Iff.mp _ (¬Tropic.Cmp q7 q23 q8 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                  have q71 := @Iff.mp _ (¬Tropic.Cmp q7 q33 q8 q9) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                                                                  have q72 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q7 q24 8 q8 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 9 _ 13 rfl rfl) (Tropic.Step.cost_lb q7 q8)
                                                                    (Tropic.Step.cmp_z _ _ _ _ q71) q37
                                                                  have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q24 _ q8 _ (@Tropic.spot_intro q7 q24 9 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q8 q30)) _ q72
                                                                  have q74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q24 _ _ (@Tropic.Mag.ofOne q7 q24 _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl))) _ q73
                                                                  have q75 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q24 8 q8 13 rfl rfl) q70 q12 _ q74
                                                                    (@Tropic.checked q7 q24 _ 13 rfl rfl)
                                                                  have q78 := @Iff.mp _ (¬Tropic.Cmp q7 q11 (Scale.v q3.h) q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q5))
                                                                  have q79 := Tropic.Mag.weak _ _ _ q35 _ _ (@Tropic.spot_intro q7 q24 11 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 12 _ 13 rfl rfl) (@Tropic.Step.cost_lb q7 _)
                                                                    (Tropic.Step.cmp_z _ _ _ _ q78) q37
                                                                  have q80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q24 _ _ _ (@Tropic.spot_intro q7 q24 12 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ q29)) _ q79
                                                                  have q81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q24 _ _ (@Tropic.Mag.ofOne q7 q24 _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl))) _ q80
                                                                  have q82 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 11 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                    (@And.left _ _ (@And.right _ _ q5))) q12 _ q81 (@Tropic.checked q7 q24 _ 13 rfl rfl)
                                                                  have q83 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.h) (Scale.v q4) q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q5))
                                                                  have q84 := Tropic.Mag.weak _ _ _ q35 _ _ (@Tropic.spot_intro q7 q24 13 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 14 _ 13 rfl rfl) (@Tropic.Step.cost_lb q7 _)
                                                                    (Tropic.Step.cmp_z _ _ _ _ q83) q37
                                                                  have q85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q24 _ _ _ (@Tropic.spot_intro q7 q24 14 _ 13 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ q22 q31)) _ q84
                                                                  have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q24 _ _ (@Tropic.Mag.ofOne q7 q24 _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl))) _ q85
                                                                  have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 13 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                    (@And.right _ _ (@And.right _ _ q5))) q12 _ q86 (@Tropic.checked q7 q24 _ 13 rfl rfl)
                                                                  have q89 := fun (q1 : ¬Scale.Mod q4 (Slot.mu w)) => have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) _ _ q25 q1 q12 _ q61 q62 :);
                                                                    have q76 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q63 q69) q75 :); have q77 := (Tropic.Mag.joinOut _ _ _ _ q76 (@Tropic.Mag.forceOut q7 q24 _ q8 q9 _
                                                                    (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 10 _ 13 rfl rfl) q10 q12 _ (@Tropic.Mag.weak q7 q24 _ q11 _ _
                                                                    (@Tropic.spot_intro q7 q24 10 _ 13 rfl rfl) q9 _ (Tropic.spot_intro q7 q24 0 q9 13 rfl rfl) (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.rightMark q7 _ _ q11
                                                                    (Tropic.Mag.leftMark _ _ _ _ q29))) (@Tropic.checked q7 q24 _ 13 rfl rfl)) :); have q88 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q77 q82) q87 :);
                                                                    (Tropic.Mag.finish _ _ q88 :)
                                                                  exact Classical.byContradiction q89)),mul_sub]
  apply (u.free_knot l h.has _).kernel
  rw [u.res_canon l h.has lw]
  exact u.free_knot lw' h.has _

end Sync

namespace Span

variable {z : Plates true} [Rooted z] (b : Span z)

/-- Between-cut lens length computed as leak difference modulo low-side kernel. -/
def angle (s t p) := b.spread (z.lo s t p).ker
omit [Rooted z] in
theorem legal_angle : Legal b.angle := by unfold angle; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_spread b J_2) (Plot.app
                                            (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›) (legal_auto Mode.canon J_2)) (Plot.app (Plot.app (Plot.app
  (Hom.legal_ker J_2) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›)
  (legal_auto Mode.canon J_2))) (Plot.app (Plot.app (Plot.app (Plates.legal_Lens z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
  (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)) (Plot.app (Plot.app (Plot.app (Plates.legal_lo z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
  (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›))

variable {s t p k} (h : z.Pairing s t p k)
include h

set_option maxHeartbeats 4000000 in
/-- Lens-length increment: on thin low-side layers the roll prefix
is detected. -/
theorem layer_gap {w} (lw : w ≤ s) (wi : w.I = s.I)
    (hw : z.Pairing w t p k) :
    b.amount * z.G.res ((t.t - (s.t - w.t)) * p.log / t.b) *
      z.G.res ((s.t - w.t) * t.ell) ≤ b.angle s t p - b.angle w t p := by
  have l := h.low
  have r := h.high
  have hp := h.has
  have lw' := hw.low
  have t0 := ((w.le_def s).mp lw).2
  rw [mul_comm b.amount,mul_assoc,amount, sub_mul (z.mass _)]
  unfold angle spread
  rw [sub_sub_sub_comm, b.syncU.layer h lw hw, b.syncL.layer h lw hw]
  exact spread_roll (inf_le_inf (z.knot_mono b.le ..) le_rfl) (z.free_Y_mass l hp z.valid_canon)
    (b.syncL.free_layer h lw wi) (b.syncU.free_layer h lw wi)
    (mul_le_mul_of_nonneg_right (z.mass_mono b.le) (by (set_option backward.isDefEq.respectTransparency false in
                                                        let q2 := z.toParams
                                                        let q3 := q2.toSettings
                                                        let q4 := q3.G
                                                        let q5 := Slot.t s - Slot.t w
                                                        let q6 := q5 * Slot.ell t
                                                        let q7 := Scale.res q4 q6
                                                        have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                                        let q11 := Scale.v q4
                                                        let q12 := Tropic.Step.one q10
                                                        have q13 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                        have q14 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v (Params.d q2)) q3.bar q12) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                                                        have q15 := Tropic.Step.cmp_link q10 (Scale.v q3.r) q3.bar q12 (And.left q13) (Tropic.Step.cmp_z _ _ _ _ q14)
                                                        let q16 := Params.slotCap q2
                                                        let q17 := Params.floorWide q2
                                                        let q18 := Scale.v q3.u
                                                        have q19 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q11 q16) q17) (Scale.v
                                                          (Params.d q2))) (Scale.v q3.r)) (Scale.v q3.h)) q18)
                                                        have q20 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)
                                                        have q21 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20)
                                                        have q22 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q21)
                                                        let q23 := Scale.R.val q7
                                                        let q24 := q6 - q23
                                                        let q25 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q4 0) q23
                                                        let q26 := HB.ell (Slot.I t)
                                                        have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                        let q28 := Tropic.Step.zero q10
                                                        let q29 : (Tropic.Basis q10) := { base := 23, env := Tropic.fork q10 13 (Tropic.fork q10 6 (Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q24) (Tropic.fork q10 1 (fun h => q12)
                                                                                            fun h => q25)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => q23) fun h => Tropic.Op.sub q10 (Slot.t w) (Slot.t s)) (Tropic.fork q10 5 (fun h =>
                                                                                            Slot.t s) fun h => Slot.t w))) (Tropic.fork q10 9 (Tropic.fork q10 7 (fun h => q5) (Tropic.fork q10 8 (fun h => Tropic.Op.sub q10 (Slot.t s) q16)
                                                                                            fun h => q16)) (Tropic.fork q10 11 (Tropic.fork q10 10 (fun h => q6) fun h => q26) (Tropic.fork q10 12 (fun h => Tropic.Step.cost q10 q16) fun h =>
                                                                                            HPrime.log p)))) (Tropic.fork q10 20 (Tropic.fork q10 16 (Tropic.fork q10 14 (fun h => q17) (Tropic.fork q10 15 (fun h => Tropic.Step.cost q10 q17)
                                                          fun h => Scale.v (Params.d q2))) (Tropic.fork q10 18 (Tropic.fork q10 17 (fun h => Tropic.Step.cost q10 (Scale.v (Params.d q2))) fun h => q3.bar) (Tropic.fork q10 19 (fun h =>
                                                          Scale.v q3.h) fun h => Tropic.Step.cost q10 (Scale.v q3.h)))) (Tropic.fork q10 23 (Tropic.fork q10 21 (fun h => q11) (Tropic.fork q10 22 (fun h => Tropic.Step.cost q10 q11) fun h =>
                                                          Tropic.Op.sub q10 q12 q26)) (Tropic.fork q10 25 (Tropic.fork q10 24 (fun h => Tropic.Op.inv q10 2) fun h => 1 / 2) (Tropic.fork q10 26 (fun h => Tropic.Op.sub q10 (1 / 2)
                                                          (HPrime.log p)) fun h => q28)))) }
                                                        have q30 := Tropic.spot_intro q10 q29 12 (Tropic.Step.cost q10 q16) 23 rfl rfl
                                                        have q31 := @Iff.mp _ (¬Tropic.Cmp q10 q18 q16 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                        let q32 := Tropic.Step.two q10
                                                        have q33 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q11 q16) q17) (Scale.v
                                                          (Params.d q2))) (Scale.v q3.r)) (Scale.v q3.h)) q18)
                                                        have q34 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q10 q29 9 q16 23 rfl rfl) _ _ q30 (Tropic.Step.cost_lb q10 q16) (Tropic.Step.cmp_z _ _ _ _ q31) q33
                                                        have q35 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q30 q22) _ q34
                                                        have q37 := Tropic.spot_intro q10 q29 13 (HPrime.log p) 23 rfl rfl
                                                        have q39 := Tropic.spot_intro q10 q29 24 (Tropic.Op.inv q10 2) 23 rfl rfl
                                                        have q40 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q10 2)
                                                        have q41 := Tropic.Lin.rscale _ _ _ _ q39 _ _ (Tropic.spot_intro q10 q29 1 q12 23 rfl rfl) _ _ q40
                                                        have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q29 _ (@Tropic.Lin.radd q10 q29 _ _ (@Tropic.spot_intro q10 q29 23 _ 23 rfl rfl) q26 _
                                                          (Tropic.spot_intro q10 q29 11 q26 23 rfl rfl) q12 _ (Tropic.spot_intro q10 q29 1 q12 23 rfl rfl) (@Tropic.Op.subRow q10 q12 q26))) _ q41
                                                        have q43 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q10 q12 2) (Tropic.Op.oneRow q10)
                                                        have q44 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q10 q29 25 (1 / 2) 23 rfl rfl) _ _ q39 _ _ q43
                                                        have q45 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q44 2) _ (@Tropic.Lin.rzTimes q10 q29 _ (@Tropic.Lin.radd q10 q29 _ _
                                                          (@Tropic.spot_intro q10 q29 26 _ 23 rfl rfl) _ _ q37 _ _ (Tropic.spot_intro q10 q29 25 (1 / 2) 23 rfl rfl) (@Tropic.Op.subRow q10 _ _)) 2)
                                                        have q46 := Tropic.Lin.ofZero _ _ true q26 _ (Tropic.Lin.rzPlus _ _ _ q42 _ q45)
                                                        have q50 := fun (q48 : ¬Tropic.Good q10 true false (Tropic.Op.sub q10 q12 q26)) => @Iff.mp (q26 < 1) _ (Tropic.Op.ltNot q10 q26 q12) (Slot.ell_lt t) (@Iff.mpr _ _
                                                          (@Tropic.Op.leSub q10 q12 q26) (@Tropic.Step.sign_cover q10 _ q48))
                                                        have q51 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (@Tropic.spot_intro q10 q29 23 _ 23 rfl rfl) (Classical.byContradiction q50)
                                                        have q52 := Tropic.spot_intro q10 q29 26 (Tropic.Op.sub q10 (1 / 2) (HPrime.log p)) 23 rfl rfl
                                                        have q53 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q10 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                                        have q54 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26))) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q52 q53) 2
                                                        have q55 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 23)) q51 _ q54
                                                        have q58 := fun (q38 : ¬Tropic.Promo q10 true q26 (HPrime.log p)) => have q47 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))
                                                          (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q37 q38) 2 :); have q56 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q46 _ q47) _ q55 :);
                                                          (Tropic.Lin.finish q10 q29 true q26 true (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.spot_intro q10 q29 11 q26 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 24)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 1))))
                                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 25)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                             (Nat.pow 23 24)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 26)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 23 25)))) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 23))
                                                             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26))) 2))) q56 0 (@Tropic.checked q10 q29 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q10 q28 q26)
                                                          (@HB.ell_pos _)) :)
                                                        have q59 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q58)
                                                        have q62 := fun (q60 : Tropic.Good q10 false false q26) => @Iff.mp (0 < q26) (¬Tropic.Good q10 true true q26) (Tropic.Op.ltNot q10 q28 q26) (HB.ell_pos (Slot.I t))
                                                          (Tropic.Step.of_zero q10 q26 true q60)
                                                        have q63 := Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ (Tropic.spot_intro q10 q29 1 q12 23 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q32 _ _ q59 q62)
                                                          (@Tropic.Mag.rightMark q10 _ _ q18 q19)
                                                        have q65 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q29 _ _ (@Tropic.spot_intro q10 q29 8 _ 23 rfl rfl) q16 _ (Tropic.spot_intro q10 q29 9 q16 23 rfl rfl) _ _
                                                          (@Tropic.spot_intro q10 q29 5 _ 23 rfl rfl) (@Tropic.Op.subRow q10 _ q16)) _ (@Tropic.Lin.rzNeg q10 q29 _ (@Tropic.Lin.radd q10 q29 q5 _
                                                          (Tropic.spot_intro q10 q29 7 q5 23 rfl rfl) _ _ (@Tropic.spot_intro q10 q29 6 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q10 q29 5 _ 23 rfl rfl) (@Tropic.Op.subRow q10 _ _)))
                                                        have q68 := Tropic.spot_intro q10 q29 8 (Tropic.Op.sub q10 (Slot.t s) q16) 23 rfl rfl
                                                        have q69 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 (Slot.t s) q16)) (Tropic.Op.leSub q10 (Slot.t s) q16) (@And.right _ _ (@And.right _ _ l))
                                                        have q70 := Tropic.spot_intro q10 q29 6 (Slot.t w) 23 rfl rfl
                                                        have q73 := fun (q71 : ¬Tropic.Good q10 true false (Slot.t w)) => @Iff.mp (0 < Slot.t w) (¬Tropic.Good q10 true true (Slot.t w)) (Tropic.Op.ltNot q10 q28 (Slot.t w)) (Slot.t_pos w)
                                                          (Tropic.Step.sign_cover _ _ q71)
                                                        have q74 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q70 (Classical.byContradiction q73)
                                                        have q75 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q68 q69) (Tropic.Pack.spot (Nat.pow 23 6)) q74
                                                        have q78 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q10 q29 _ (@Tropic.Lin.radd q10 q29 _ _ (@Tropic.spot_intro q10 q29 4 _ 23 rfl rfl) _ _
                                                          (@Tropic.spot_intro q10 q29 5 _ 23 rfl rfl) _ _ q70 (@Tropic.Op.subRow q10 _ _)) _ (@Tropic.Lin.radd q10 q29 q5 _ (Tropic.spot_intro q10 q29 7 q5 23 rfl rfl) _ _ q70 _ _
                                                          (@Tropic.spot_intro q10 q29 5 _ 23 rfl rfl) (@Tropic.Op.subRow q10 _ _)))
                                                        have q79 := Tropic.spot_intro q10 q29 4 (Tropic.Op.sub q10 (Slot.t w) (Slot.t s)) 23 rfl rfl
                                                        have q80 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 (Slot.t w) (Slot.t s))) (Tropic.Op.leSub q10 (Slot.t w) (Slot.t s)) t0
                                                        have q81 := Tropic.Lin.plus _ _ _ _ _ q78 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q79 q80)
                                                        have q83 := fun (q77 : ¬Tropic.Good q10 true false q5) => Tropic.Lin.finish q10 q29 true q5 false (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q10 q29 7 q5 23 rfl rfl)
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) q81 0 (@Tropic.checked q10 q29 _ 23 rfl rfl) q77
                                                        have q97 := @Iff.mp _ (¬Tropic.Cmp q10 q16 q17 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                        have q98 := @Iff.mp _ (¬Tropic.Cmp q10 q18 q17 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                        have q99 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q10 q29 14 q17 23 rfl rfl) _ _ (@Tropic.spot_intro q10 q29 15 _ 23 rfl rfl) (Tropic.Step.cost_lb q10 q17)
                                                          (Tropic.Step.cmp_z _ _ _ _ q98) q33
                                                        have q100 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q29 _ q17 _ (@Tropic.spot_intro q10 q29 15 _ 23 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ q17 q21)) _ q99
                                                        have q101 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q29 _ _ (@Tropic.Mag.ofOne q10 q29 _ (Tropic.spot_intro q10 q29 1 q12 23 rfl rfl))) _ q100
                                                        have q102 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q29 1 q12 23 rfl rfl) _ _ (Tropic.spot_intro q10 q29 14 q17 23 rfl rfl) q97 q15 _ q101
                                                          (@Tropic.checked q10 q29 _ 23 rfl rfl)
                                                        have q103 := @Iff.mp _ (¬Tropic.Cmp q10 q17 (Scale.v (Params.d q2)) q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                        have q104 := @Iff.mp _ (¬Tropic.Cmp q10 q18 (Scale.v (Params.d q2)) q12) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                                                        have q105 := Tropic.Mag.weak _ _ _ q32 _ _ (@Tropic.spot_intro q10 q29 16 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q10 q29 17 _ 23 rfl rfl) (@Tropic.Step.cost_lb q10 _)
                                                          (Tropic.Step.cmp_z _ _ _ _ q104) q33
                                                        have q106 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q29 _ _ _ (@Tropic.spot_intro q10 q29 17 _ 23 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ _
                                                          (Tropic.Mag.leftMark _ _ _ _ q20))) _ q105
                                                        have q107 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q29 _ _ (@Tropic.Mag.ofOne q10 q29 _ (Tropic.spot_intro q10 q29 1 q12 23 rfl rfl))) _ q106
                                                        have q108 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q29 1 q12 23 rfl rfl) _ _ (@Tropic.spot_intro q10 q29 16 _ 23 rfl rfl) q103 q15 _ q107
                                                          (@Tropic.checked q10 q29 _ 23 rfl rfl)
                                                        have q111 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q3.r) (Scale.v q3.h) q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q13))
                                                        have q112 := Tropic.Mag.weak _ _ _ q32 _ _ (@Tropic.spot_intro q10 q29 19 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q10 q29 20 _ 23 rfl rfl) (@Tropic.Step.cost_lb q10 _)
                                                          (Tropic.Step.cmp_z _ _ _ _ q111) q33
                                                        have q113 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q29 _ _ _ (@Tropic.spot_intro q10 q29 20 _ 23 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ _
                                                          (Tropic.Mag.leftMark _ _ _ _ q19))) _ q112
                                                        have q114 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q29 _ _ (@Tropic.Mag.ofOne q10 q29 _ (Tropic.spot_intro q10 q29 1 q12 23 rfl rfl))) _ q113
                                                        have q115 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q29 1 q12 23 rfl rfl) _ _ (@Tropic.spot_intro q10 q29 19 _ 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                          (@And.right _ _ q13))) q15 _ q114 (@Tropic.checked q10 q29 _ 23 rfl rfl)
                                                        have q116 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q3.h) q11 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q13))
                                                        have q117 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q10 q29 21 q11 23 rfl rfl) _ _ (@Tropic.spot_intro q10 q29 22 _ 23 rfl rfl) (Tropic.Step.cost_lb q10 q11)
                                                          (Tropic.Step.cmp_z _ _ _ _ q116) q33
                                                        have q118 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q29 _ q11 _ (@Tropic.spot_intro q10 q29 22 _ 23 rfl rfl) (@Tropic.Mag.leftMark q10 _ q11 q16
                                                          (Tropic.Mag.leftMark _ _ _ _ q21))) _ q117
                                                        have q119 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q29 _ _ (@Tropic.Mag.ofOne q10 q29 _ (Tropic.spot_intro q10 q29 1 q12 23 rfl rfl))) _ q118
                                                        have q120 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q29 1 q12 23 rfl rfl) _ _ (Tropic.spot_intro q10 q29 21 q11 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                          (@And.right _ _ q13))) q15 _ q119 (@Tropic.checked q10 q29 _ 23 rfl rfl)
                                                        have q122 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q29 1 q12 23 rfl rfl) _ _ (Tropic.spot_intro q10 q29 9 q16 23 rfl rfl) q31 q15 _ (@Tropic.Mag.plus q10 q29 _ _
                                                          (@Tropic.Mag.ofUnit q10 q29 _ _ (@Tropic.Mag.ofOne q10 q29 _ (Tropic.spot_intro q10 q29 1 q12 23 rfl rfl))) _ q35) (@Tropic.checked q10 q29 _ 23 rfl rfl)
                                                        have q124 := fun (q8 : ¬Tropic.Cmp q10 q11 q6 q12) => have q36 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofMul q10 _ q5 _
                                                          (@Tropic.spot_intro q10 _ 7 q5 23 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 11 _ 23 rfl rfl) q6 _ (@Tropic.spot_intro q10 _ 10 q6 23 rfl rfl) rfl
                                                          (@Tropic.Step.cmp_z q10 q11 q6 q12 q8))) _ q35 :); have q86 := (fun (q76 : Tropic.Good q10 true true q5) => have q84 := (Tropic.Step.sign_zero _ _
                                                          (Classical.byContradiction q83) q76 :); (Tropic.Step.cmp_z _ _ _ _ q8 (Tropic.Step.prod_left q10 q5 q26 q6 rfl q84) :) :); have q88 := (fun (q64 : ¬Tropic.Promo q10 true q5 q16) =>
                                                          have q66 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q29 9 q16 23 rfl rfl) q64 :); have q67 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q65)
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q66 :); (Tropic.Lin.finish q10 q29 true q5 true (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q10 q29 7 q5 23 rfl rfl)
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 23 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.spot
                                                          (Nat.pow 23 6)))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q75) 0 (@Tropic.checked q10 q29 _ 23 rfl rfl) q86 :) :); have q89 := (Tropic.Step.promo_cmp _ _ _ _
                                                          (Classical.byContradiction q88) :); have q92 := (fun (q90 : Tropic.Good q10 false false q5) => Tropic.Step.cmp_z _ _ _ _ q8 (Tropic.Step.prod_left q10 q5 q26 q6 rfl q90) :);
                                                          have q93 := (Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q10 q29 7 q5 23 rfl rfl) _ _ (Tropic.spot_intro q10 q29 9 q16 23 rfl rfl) q89 q92 q33 :);
                                                          have q94 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q29 _ q32 q26 _ (Tropic.spot_intro q10 q29 11 q26 23 rfl rfl) _ _ q37 q59 q62 q33) _ q93 :);
                                                          have q95 := (Tropic.Mag.plus _ _ _ _ q36 _ (Tropic.Mag.plus _ _ _ _ q63 _ q94) :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 1 q12 23 rfl rfl) _ _
                                                          (@Tropic.spot_intro q10 _ 10 q6 23 rfl rfl) q8 q15 _ q95 (@Tropic.checked q10 q29 _ 23 rfl rfl) :); have q109 := (Tropic.Mag.joinOut _ _ _ _
                                                          (Tropic.Mag.joinOut _ _ _ _ q96 q102) q108 :); have q110 := (Tropic.Mag.joinOut _ _ _ _ q109 (@Tropic.Mag.forceOut q10 q29 _ _ q12 _ (Tropic.spot_intro q10 q29 1 q12 23 rfl rfl) _ _
                                                          (@Tropic.spot_intro q10 q29 18 _ 23 rfl rfl) q14 q15 _ (@Tropic.Mag.weak q10 q29 _ _ _ _ (@Tropic.spot_intro q10 q29 18 _ 23 rfl rfl) q12 _
                                                          (Tropic.spot_intro q10 q29 1 q12 23 rfl rfl) (And.left q13) (Tropic.Step.cmp_z _ _ _ _ q14) (@Tropic.Mag.rightMark q10 _ _ _ q20)) (@Tropic.checked q10 q29 _ 23 rfl rfl)) :);
                                                          have q121 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q110 q115) q120 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q121 q122) :)
                                                        have q125 := Tropic.Op.impApp _ _ (@Scale.res_approx q4 q6) (Classical.byContradiction q124)
                                                        have q126 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q24) (@Iff.refl _) q125
                                                        have q131 := fun (q129 : ¬Tropic.Good q10 true false q26) => @Iff.mp (0 < q26) (¬Tropic.Good q10 true true q26) (Tropic.Op.ltNot q10 q28 q26) (HB.ell_pos (Slot.I t))
                                                          (Tropic.Step.sign_cover _ _ q129)
                                                        have q132 := Tropic.Step.prod_sign q10 q5 q26 q6 rfl false false (Classical.byContradiction q83) (Classical.byContradiction q131)
                                                        have q133 := fun (q128 : Tropic.Promo q10 false q23 q6) => Tropic.Step.promo_sign _ _ _ _ q128 q132
                                                        have q134 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q29 10 q6 23 rfl rfl) q133
                                                        have q157 := Tropic.Lin.ofZero _ _ false q25 _ (@Tropic.Lin.rzNeg q10 q29 _ (@Tropic.Lin.radd q10 q29 q25 _ (Tropic.spot_intro q10 q29 2 q25 23 rfl rfl) q23 _
                                                          (Tropic.spot_intro q10 q29 3 q23 23 rfl rfl) q28 _ (@Tropic.spot_intro q10 q29 27 q28 23 rfl rfl) (@Tropic.Op.subRow q10 q28 q23)))
                                                        have q158 := Tropic.Lin.ofGood _ _ false q25 true _ _ (Tropic.spot_intro q10 q29 27 q28 23 rfl rfl) rfl
                                                        have q166 := Tropic.checked q10 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))))) 23 rfl rfl
                                                        have q168 := fun (q1 : ¬0 ≤ q7) => have q139 := (fun (q138 : Tropic.Good q10 true false q23) => q1 (@Iff.mpr _ _ (@RTrop.le q4 _ q7) q138) :); have q141 := (fun
                                                          (q127 : ¬Tropic.Promo q10 true q23 q24) => have q135 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q29 0 q24 23 rfl rfl) q127 :); have q136 := (Tropic.Lin.plus _ _ _ _
                                                          (Tropic.Pack.spot (Nat.pow 23 10)) q134 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q135 :); have q137 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q29 _ q23 _
                                                          (@Tropic.Lin.radd q10 q29 q24 _ (@Tropic.spot_intro q10 q29 0 q24 23 rfl rfl) q23 _ (Tropic.spot_intro q10 q29 3 q23 23 rfl rfl) q6 _ (@Tropic.spot_intro q10 q29 10 q6 23 rfl rfl)
                                                          (@Tropic.Op.subRow q10 q6 q23))) _ q136 :); (Tropic.Lin.finish q10 q29 true q23 false (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q10 q29 3 q23 23 rfl rfl) (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) q137 0 (@Tropic.checked q10 q29 _ 23 rfl rfl) q139 :) :);
                                                          have q142 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q141) :); have q145 := (fun (q143 : Tropic.Good q10 false false q23) => have q144 := (@Iff.mpr _
                                                          (Tropic.Good q10 true false q23) (@RTrop.le q4 0 q7) (Tropic.Step.of_zero q10 q23 false q143) :); (q1 q144 :) :); have q150 := (fun (q147 : @Eq (NSA.Obj.El (fixed ℝ))
                                                          (@Scale.R.val q4 0) q23) => have q148 := (Tropic.Step.of_zero q10 q23 false (@Iff.mp _ _ (@Tropic.Op.eqZero q10 q23) q147) :); have q149 := (@Iff.mpr _
                                                          (Tropic.Good q10 true false q23) (@RTrop.le q4 0 q7) q148 :); (q1 q149 :) :); have q151 := (Tropic.Op.impApp _ _ (@Scale.R.gap q4 0 q7) (Iff.mpr (@Iff.refl _) q150) :);
                                                          have q153 := (fun (q146 : ¬Tropic.Cmp q10 q11 q12 q25) => @Iff.mp _ (¬¬Grow q11 1 q25) (@Iff.refl _) q151 (@Iff.mpr _ _ (@Iff.refl _) q146) :);
                                                          have q154 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q29 1 q12 23 rfl rfl) _ _ (Tropic.spot_intro q10 q29 2 q25 23 rfl rfl) (Classical.byContradiction q153) q15
                                                          (Tropic.Mag.rootMark q10 q11) :); have q155 := (Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q10 q29 3 q23 23 rfl rfl) _ _ (Tropic.spot_intro q10 q29 0 q24 23 rfl rfl) q142 q145
                                                          (Tropic.Mag.twoMark q10 q11) :); have q161 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q153) q15 :); have q163 := (fun (q156 : ¬Tropic.Cmp q10 q32 q25 q23) =>
                                                          have q159 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q29 3 q23 23 rfl rfl) q156 :); have q160 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 23 27))) q158 (Tropic.Pack.spot (Nat.pow 23 3)) q159 :); (Tropic.Lin.finish q10 q29 false q25 true (Tropic.Pack.spot (Nat.pow 23 2))
                                                          (Tropic.spot_intro q10 q29 2 q25 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot
                                                          (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 27))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 27))) (Tropic.Pack.spot (Nat.pow 23 3))))
                                                          (Tropic.Lin.plus _ _ _ _ _ q157 _ q160) 0 (@Tropic.checked q10 q29 _ 23 rfl rfl) q161 :) :); have q164 := (Tropic.Mag.weak _ _ _ _ _ _
                                                          (Tropic.spot_intro q10 q29 2 q25 23 rfl rfl) _ _ (Tropic.spot_intro q10 q29 3 q23 23 rfl rfl) (Classical.byContradiction q163) q161 (Tropic.Mag.twoMark q10 q11) :);
                                                          have q165 := (Tropic.Mag.plus _ _ _ _ q154 _ (Tropic.Mag.plus _ _ _ _ q155 _ q164) :); have q167 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q29 0 q24 23 rfl rfl) _ _
                                                          (Tropic.spot_intro q10 q29 1 q12 23 rfl rfl) q126 (Tropic.Step.cmp_link _ q32 _ _ q142 q145) _ q165 q166 :); (Tropic.Mag.finish _ _ q167 :)
                                                        exact Classical.byContradiction q168)))
    (by unfold Params.B; (set_option backward.isDefEq.respectTransparency false in
                          let q2 := z.toParams
                          let q3 := q2.toSettings
                          let q4 := q3.G
                          let q5 := Slot.t t - (Slot.t s - Slot.t w)
                          let q6 := q5 * HPrime.log p
                          let q7 := q6 / Slot.b t
                          let q8 := Scale.res q4 q7
                          let q9 := q3.bar
                          let q10 := Scale.res q4 q9
                          have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q13 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q12 }
                          let q14 := Scale.v q4
                          let q15 := Tropic.Step.one q13
                          let q16 := Scale.v (Params.d q2)
                          have q17 := @Iff.mp _ (¬Tropic.Cmp q13 q16 q9 q15) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                          have q18 := Tropic.Step.cmp_link q13 (Scale.v q3.r) q9 q15 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q17)
                          let q19 := Scale.R.val q10
                          let q20 := q9 - q19
                          let q21 := (Slot.a t)⁻¹
                          let q22 := Params.slotCap q2
                          let q23 := HB.a (Slot.I t)
                          let q24 := HB.b (Slot.I t)
                          let q25 := Tropic.Op.inv q13 q24
                          let q26 := Params.floorWide q2
                          have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          let q28 := Tropic.Op.inv q13 2
                          let q29 := Tropic.Op.sub q13 q24 (2 * Slot.a t)
                          let q30 := Tropic.Op.sub q13 q24 q23
                          let q31 := Scale.R.val q8
                          let q32 := q7 - q31
                          let q33 : (Tropic.Basis q13) := { base := 31, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q20) fun h => q15) (Tropic.fork q13 2 (fun h => q9)
                                                              fun h => Scale.v q3.h)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => Tropic.Step.cost q13 (Scale.v q3.h)) fun h => q14) (Tropic.fork q13 6 (fun h => Tropic.Step.cost q13 q14)
                                                              (Tropic.fork q13 7 (fun h => q19) fun h => Tropic.Op.sub q13 q21 q22)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => q22) fun h => q21)
                                                              (Tropic.fork q13 11 (fun h => q23) (Tropic.fork q13 12 (fun h => q5) fun h => HPrime.log p))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q6) fun h => q24)
                                                              (Tropic.fork q13 16 (fun h => q25) (Tropic.fork q13 17 (fun h => q7) fun h => Tropic.Step.cost q13 q22))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20
                            (Tropic.fork q13 19 (fun h => q26) fun h => Tropic.Step.cost q13 q26) (Tropic.fork q13 21 (fun h => q16) (Tropic.fork q13 22 (fun h => Tropic.Step.cost q13 q16) fun h => 1 / 2))) (Tropic.fork q13 25
                            (Tropic.fork q13 24 (fun h => q28) fun h => Tropic.Op.sub q13 (1 / 2) (HPrime.log p)) (Tropic.fork q13 26 (fun h => Tropic.Op.sub q13 (Slot.t t) q22) (Tropic.fork q13 27 (fun h => Slot.t t) fun h =>
                            Tropic.Op.sub q13 (Slot.t w) (Slot.t s))))) (Tropic.fork q13 33 (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => Slot.t s) fun h => Slot.t w) (Tropic.fork q13 31 (fun h => Slot.t s - Slot.t w)
                            (Tropic.fork q13 32 (fun h => 2 * Slot.a t) fun h => q29))) (Tropic.fork q13 35 (Tropic.fork q13 34 (fun h => q30) fun h => Tropic.Op.sub q13 q31 q19) (Tropic.fork q13 36 (fun h => q31) (Tropic.fork q13 37
                            (fun h => q32) fun h => Tropic.Op.sub q13 (Slot.t s) q22))))) }
                          have q34 := Tropic.spot_intro q13 q33 4 (Tropic.Step.cost q13 (Scale.v q3.h)) 31 rfl rfl
                          have q35 := Tropic.Mag.rootMark q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Scale.v q3.r) (Scale.v q3.h)) q14)
                          have q36 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q35)
                          have q37 := @Iff.mp _ (¬Tropic.Cmp q13 (Scale.v q3.r) (Scale.v q3.h) q15) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))
                          let q38 := Tropic.Step.two q13
                          have q39 := Tropic.spot_intro q13 q33 3 (Scale.v q3.h) 31 rfl rfl
                          have q40 := Tropic.Mag.twoMark q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Scale.v q3.r) (Scale.v q3.h)) q14)
                          have q41 := Tropic.Mag.weak _ _ _ q38 _ _ q39 _ _ q34 (Tropic.Step.cost_lb q13 (Scale.v q3.h)) (Tropic.Step.cmp_z _ _ _ _ q37) q40
                          have q42 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q34 q36) _ q41
                          have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ _ _ (@Tropic.Mag.ofOne q13 _ _ (@Tropic.spot_intro q13 _ 1 q15 31 rfl rfl))) _ q42
                          have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q13 _ 1 q15 31 rfl rfl) _ _ (@Tropic.spot_intro q13 _ 3 _ 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))) q18 _ q43
                            (@Tropic.checked q13 q33 _ 31 rfl rfl)
                          have q45 := @Iff.mp _ (¬Tropic.Cmp q13 (Scale.v q3.h) q14 q15) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
                          have q46 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q13 q33 5 q14 31 rfl rfl) _ _ (@Tropic.spot_intro q13 q33 6 _ 31 rfl rfl) (Tropic.Step.cost_lb q13 q14) (Tropic.Step.cmp_z _ _ _ _ q45) q40
                          have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q13 q33 _ q14 _ (@Tropic.spot_intro q13 q33 6 _ 31 rfl rfl) (@Tropic.Mag.rightMark q13 _ _ q14 q35)) _ q46
                          have q48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q33 _ _ (@Tropic.Mag.ofOne q13 q33 _ (Tropic.spot_intro q13 q33 1 q15 31 rfl rfl))) _ q47
                          have q49 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q33 1 q15 31 rfl rfl) _ _ (Tropic.spot_intro q13 q33 5 q14 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))) q18 _ q48
                            (@Tropic.checked q13 q33 _ 31 rfl rfl)
                          have q52 := fun (q11 : ¬Tropic.Cmp q13 q14 q9 q15) => have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q33 1 q15 31 rfl rfl) _ _ (Tropic.spot_intro q13 q33 2 q9 31 rfl rfl) q11 q18 _
                            (@Tropic.Mag.weak q13 q33 _ _ q9 _ (Tropic.spot_intro q13 q33 2 q9 31 rfl rfl) q15 _ (Tropic.spot_intro q13 q33 1 q15 31 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q17)
                            (@Tropic.Mag.leftMark q13 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q35))) (@Tropic.checked q13 q33 _ 31 rfl rfl) :); have q51 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q49) q50 :);
                            (Tropic.Mag.finish _ _ q51 :)
                          have q53 := Tropic.Op.impApp _ _ (@Scale.res_approx q4 q9) (Classical.byContradiction q52)
                          have q54 := @Iff.mp _ (¬Tropic.Cmp q13 q14 q15 q20) (@Iff.refl _) q53
                          let q59 := Tropic.Step.zero q13
                          have q63 := fun (q58 : Tropic.Good q13 false false q23) => have q60 := (Iff.mpr (Tropic.Step.inv_good q13 q23 q21 rfl false false) q58 :); have q61 := (Iff.mp (Tropic.Step.inv_good q13 q23 q21 rfl true true)
                            (Tropic.Step.of_zero q13 q21 true q60) :); (@Iff.mp (0 < q23) (¬Tropic.Good q13 true true q23) (Tropic.Op.ltNot q13 q59 q23) (HB.a_pos (Slot.I t)) q61 :)
                          have q64 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q13 q33 11 q23 31 rfl rfl) _ _ (Tropic.spot_intro q13 q33 10 q21 31 rfl rfl) rfl q63
                          let q65 := Scale.v q3.u
                          let q66 := Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 q16 q22) q26) q65
                          have q67 := Tropic.spot_intro q13 q33 13 (HPrime.log p) 31 rfl rfl
                          have q73 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q13 q33 _ (@Tropic.Lin.radd q13 q33 q30 _ (Tropic.spot_intro q13 q33 34 q30 31 rfl rfl) q23 _ (Tropic.spot_intro q13 q33 11 q23 31 rfl rfl) q24 _
                            (Tropic.spot_intro q13 q33 15 q24 31 rfl rfl) (@Tropic.Op.subRow q13 q24 q23))) 2
                          have q74 := Tropic.spot_intro q13 q33 32 (2 * Slot.a t) 31 rfl rfl
                          have q75 := Tropic.Op.scaleMul q13 2 q23 (2 * Slot.a t) 1 2 rfl (Tropic.Op.castRow q13 2)
                          have q76 := Tropic.Lin.rscale _ _ _ _ q74 _ _ (Tropic.spot_intro q13 q33 11 q23 31 rfl rfl) _ _ q75
                          have q77 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q33 33 q29 31 rfl rfl) _ _ q74 _ _ (Tropic.spot_intro q13 q33 15 q24 31 rfl rfl) (Tropic.Op.subRow q13 q24 (2 * Slot.a t))
                          have q78 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q76) _ q77
                          have q79 := Tropic.Lin.ofZero _ _ true q30 _ (Tropic.Lin.rzPlus _ _ _ q73 _ q78)
                          have q81 := @Iff.mp _ (Tropic.Good q13 true true q29) (Tropic.Op.leSub q13 q24 (2 * Slot.a t)) (Params.b_le t)
                          have q82 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro q13 q33 33 q29 31 rfl rfl) q81
                          have q86 := fun (q84 : Tropic.Good q13 true true q30) => Iff.mp (Tropic.Op.ltNot q13 q23 q24) (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q13 q24 q23) q84)
                          have q88 := fun (q72 : ¬Tropic.Promo q13 true q30 q24) => have q80 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q33 15 q24 31 rfl rfl) q72 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 31 15))) q80 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 33))) q82 :);
                            (Tropic.Lin.finish q13 q33 true q30 true (Tropic.Pack.spot (Nat.pow 31 34)) (Tropic.spot_intro q13 q33 34 q30 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 34)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 32)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 11)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 33))
                               (Tropic.Pack.spot (Nat.pow 31 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 31 33))))) (Tropic.Lin.plus _ _ _ _ _ q79 _ q83) 1 (@Tropic.checked q13 q33 _ 31 rfl rfl) q86 :)
                          have q89 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q88)
                          have q93 := fun (q90 : Tropic.Good q13 false false q30) => have q91 := (@Iff.mpr _ (Tropic.Good q13 true true q30) (Tropic.Op.leSub q13 q24 q23) (Tropic.Step.of_zero _ _ true q90) :);
                            (Iff.mp (Tropic.Op.ltNot q13 q23 q24) (HB.lt (Slot.I t)) q91 :)
                          have q94 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q13 q33 15 q24 31 rfl rfl) _ _ (Tropic.spot_intro q13 q33 16 q25 31 rfl rfl) rfl (Tropic.Step.cmp_link _ q38 _ _ q89 q93)
                          have q95 := Tropic.Mag.ofUnit _ _ q66 _ (Tropic.Mag.negUnit _ _ _ q94)
                          have q98 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q13 q66 _ q26 (@Tropic.Mag.leftMark q13 q66 _ q65 (@Tropic.Mag.rootMark q13 q66)))
                          have q99 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q33 18 _ 31 rfl rfl) q98
                          have q100 := @Iff.mp _ (¬Tropic.Cmp q13 q65 q22 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                          have q101 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q13 q33 9 q22 31 rfl rfl) _ _ (@Tropic.spot_intro q13 q33 18 _ 31 rfl rfl) (Tropic.Step.cost_lb q13 q22) (Tropic.Step.cmp_z _ _ _ _ q100)
                            (Tropic.Mag.twoMark q13 q66)
                          have q102 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q99 2) _ (Tropic.Mag.times _ _ _ _ q101 2)
                          have q105 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q13 q15 2) (Tropic.Op.oneRow q13)
                          have q106 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q13 q33 23 (1 / 2) 31 rfl rfl) _ _ (Tropic.spot_intro q13 q33 24 q28 31 rfl rfl) _ _ q105
                          have q107 := Tropic.Lin.rzPlus _ _ _ q106 _ (@Tropic.Lin.radd q13 q33 _ _ (@Tropic.spot_intro q13 q33 25 _ 31 rfl rfl) _ _ q67 _ _ (Tropic.spot_intro q13 q33 23 (1 / 2) 31 rfl rfl) (@Tropic.Op.subRow q13 _ _))
                          have q108 := Tropic.spot_intro q13 q33 25 (Tropic.Op.sub q13 (1 / 2) (HPrime.log p)) 31 rfl rfl
                          have q109 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q13 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                          have q112 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q13 2)
                          have q114 := fun (q104 : ¬Tropic.Promo q13 true q28 (HPrime.log p)) => have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q67 q104)
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 25))) (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q108 q109) :); have q111 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q28 _ q107) _ q110 :);
                            (Tropic.Lin.finish q13 q33 true q28 true (Tropic.Pack.spot (Nat.pow 31 24)) (Tropic.spot_intro q13 q33 24 q28 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                               (Nat.pow 31 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 24)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 25)) (Tropic.Pack.spot (Nat.pow 31 13)))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 25))))) q111 0
                               (@Tropic.checked q13 q33 _ 31 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q112) :)
                          have q115 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q114)
                          have q118 := fun (q116 : Tropic.Good q13 false false q28) => Tropic.Op.scalePos _ _ _ _ q112 (Tropic.Step.of_zero _ _ true q116)
                          have q119 := Tropic.Mag.weak _ _ _ _ _ _ q67 _ _ (Tropic.spot_intro q13 q33 1 q15 31 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q38 _ _ q115 q118)
                            (@Tropic.Mag.rightMark q13 q66 _ q65 (@Tropic.Mag.rootMark q13 q66))
                          have q133 := Tropic.spot_intro q13 q33 31 (Slot.t s - Slot.t w) 31 rfl rfl
                          have q134 := Tropic.spot_intro q13 q33 27 (Slot.t t) 31 rfl rfl
                          have q135 := Tropic.Op.subRow q13 (Slot.t t) (Slot.t s - Slot.t w)
                          have q136 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q33 12 q5 31 rfl rfl) _ _ q133 _ _ q134 q135
                          have q137 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q33 _ (@Tropic.Lin.radd q13 q33 _ _ (@Tropic.spot_intro q13 q33 31 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q13 q33 30 _ 31 rfl rfl) _ _
                            (@Tropic.spot_intro q13 q33 29 _ 31 rfl rfl) (@Tropic.Op.subRow q13 _ _))) _ q136
                          have q138 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q33 _ _ (@Tropic.spot_intro q13 q33 38 _ 31 rfl rfl) q22 _ (Tropic.spot_intro q13 q33 9 q22 31 rfl rfl) _ _ (@Tropic.spot_intro q13 q33 29 _ 31 rfl rfl)
                            (@Tropic.Op.subRow q13 _ q22)) _ q137
                          have q141 := Tropic.spot_intro q13 q33 38 (Tropic.Op.sub q13 (Slot.t s) q22) 31 rfl rfl
                          have q142 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 (Slot.t s) q22)) (Tropic.Op.leSub q13 (Slot.t s) q22) (@And.right _ _ (@And.right _ _ l))
                          have q145 := fun (q143 : ¬Tropic.Good q13 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q13 true true (Slot.t t)) (Tropic.Op.ltNot q13 q59 (Slot.t t)) (Slot.t_pos t)
                            (Tropic.Step.sign_cover _ _ q143)
                          have q146 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q134 (Classical.byContradiction q145)
                          have q147 := Tropic.spot_intro q13 q33 30 (Slot.t w) 31 rfl rfl
                          have q150 := fun (q148 : ¬Tropic.Good q13 true false (Slot.t w)) => @Iff.mp (0 < Slot.t w) (¬Tropic.Good q13 true true (Slot.t w)) (Tropic.Op.ltNot q13 q59 (Slot.t w)) (Slot.t_pos w)
                            (Tropic.Step.sign_cover _ _ q148)
                          have q151 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q147 (Classical.byContradiction q150)
                          have q152 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 27)) q146 (Tropic.Pack.spot (Nat.pow 31 30)) q151
                          have q153 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 38))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q141 q142) _ q152
                          have q157 := fun (q155 : ¬Tropic.Good q13 true false (HPrime.log p)) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q114) (Tropic.Step.sign_cover _ _ q155)
                          have q161 := fun (q159 : ¬Tropic.Good q13 true false q25) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q88) (@Iff.mp _ _ (@Tropic.Step.inv_good q13 q24 q25 rfl _ _)
                            (@Tropic.Step.sign_cover q13 q25 q159))
                          have q164 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q13 q33 _ (@Tropic.Lin.radd q13 q33 _ _ (@Tropic.spot_intro q13 q33 26 _ 31 rfl rfl) q22 _ (Tropic.spot_intro q13 q33 9 q22 31 rfl rfl) _ _ q134
                            (@Tropic.Op.subRow q13 _ q22)) _ (@Tropic.Lin.radd q13 q33 _ _ (@Tropic.spot_intro q13 q33 28 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q13 q33 29 _ 31 rfl rfl) _ _ q147 (@Tropic.Op.subRow q13 _ _))) _
                            (@Tropic.Lin.rzPlus q13 q33 _ (@Tropic.Lin.radd q13 q33 _ _ q133 _ _ q147 _ _ (@Tropic.spot_intro q13 q33 29 _ 31 rfl rfl) (@Tropic.Op.subRow q13 _ _)) _ (@Tropic.Lin.rzNeg q13 q33 _ q136))
                          have q166 := Tropic.spot_intro q13 q33 26 (Tropic.Op.sub q13 (Slot.t t) q22) 31 rfl rfl
                          have q167 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 (Slot.t t) q22)) (Tropic.Op.leSub q13 (Slot.t t) q22) (@And.right _ _ (@And.right _ _ r))
                          have q168 := Tropic.spot_intro q13 q33 28 (Tropic.Op.sub q13 (Slot.t w) (Slot.t s)) 31 rfl rfl
                          have q169 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 (Slot.t w) (Slot.t s))) (Tropic.Op.leSub q13 (Slot.t w) (Slot.t s)) t0
                          have q170 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 26))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q166 q167) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 28)))
                            (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q168 q169)
                          have q186 := Tropic.spot_intro q13 q33 8 (Tropic.Op.sub q13 q21 q22) 31 rfl rfl
                          have q187 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 q21 q22)) (Tropic.Op.leSub q13 q21 q22) (@And.left _ _ (@And.right _ _ r))
                          have q192 := fun (q190 : Tropic.Good q13 true true q21) => @Iff.mp (0 < q23) (¬Tropic.Good q13 true true q23) (Tropic.Op.ltNot q13 q59 q23) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                            (Tropic.Step.inv_good q13 q23 q21 rfl true true) q190)
                          have q194 := fun (q184 : ¬Tropic.Cmp q13 q38 q21 q22) => have q185 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q33 9 q22 31 rfl rfl) q184 :); have q188 := (Tropic.Lin.plus _ _ _ _
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q185 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q186 q187) :); have q189 := (Tropic.Lin.plus _ _ _ _ _
                            (@Tropic.Lin.ofZero q13 q33 _ q21 _ (@Tropic.Lin.radd q13 q33 _ _ (@Tropic.spot_intro q13 q33 8 _ 31 rfl rfl) q22 _ (Tropic.spot_intro q13 q33 9 q22 31 rfl rfl) q21 _ (Tropic.spot_intro q13 q33 10 q21 31 rfl rfl)
                            (@Tropic.Op.subRow q13 q21 q22))) _ q188 :); (Tropic.Lin.finish q13 q33 true q21 true (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.spot_intro q13 q33 10 q21 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))) (Tropic.Pack.plus
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) q189 0 (@Tropic.checked q13 q33 _ 31 rfl rfl) q192 :)
                          have q197 := fun (q195 : Tropic.Good q13 false false q21) => @Iff.mp (0 < q23) (¬Tropic.Good q13 true true q23) (Tropic.Op.ltNot q13 q59 q23) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                            (Tropic.Step.inv_good q13 q23 q21 rfl true true) (@Tropic.Step.of_zero q13 q21 _ q195))
                          have q198 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q33 10 q21 31 rfl rfl) _ _ (Tropic.spot_intro q13 q33 9 q22 31 rfl rfl) (Classical.byContradiction q194) q197 (Tropic.Mag.twoMark q13 q66)
                          have q202 := @Iff.mp _ (¬Tropic.Cmp q13 q22 q26 q15) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                          have q203 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q13 q33 1 q15 31 rfl rfl)
                          have q204 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q33 20 _ 31 rfl rfl) (@Tropic.Mag.rightMark q13 q66 _ q26 (@Tropic.Mag.leftMark q13 q66 _ q65 (@Tropic.Mag.rootMark q13 q66)))
                          have q205 := @Iff.mp _ (¬Tropic.Cmp q13 q65 q26 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                          have q206 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q13 q33 19 q26 31 rfl rfl) _ _ (@Tropic.spot_intro q13 q33 20 _ 31 rfl rfl) (Tropic.Step.cost_lb q13 q26) (Tropic.Step.cmp_z _ _ _ _ q205)
                            (Tropic.Mag.twoMark q13 q66)
                          have q207 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q66 _ q203) _ (Tropic.Mag.plus _ _ _ _ q204 _ q206)
                          have q208 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q33 1 q15 31 rfl rfl) _ _ (Tropic.spot_intro q13 q33 19 q26 31 rfl rfl) q202 q18 _ q207 (@Tropic.checked q13 q33 _ 31 rfl rfl)
                          have q209 := @Iff.mp _ (¬Tropic.Cmp q13 q26 q16 q15) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                          have q210 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q13 q66 _ q26 (@Tropic.Mag.leftMark q13 q66 _ q65 (@Tropic.Mag.rootMark q13 q66)))
                          have q211 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q33 22 _ 31 rfl rfl) q210
                          have q212 := @Iff.mp _ (¬Tropic.Cmp q13 q65 q16 q15) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                          have q213 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q13 q33 21 q16 31 rfl rfl) _ _ (@Tropic.spot_intro q13 q33 22 _ 31 rfl rfl) (Tropic.Step.cost_lb q13 q16) (Tropic.Step.cmp_z _ _ _ _ q212)
                            (Tropic.Mag.twoMark q13 q66)
                          have q214 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q66 _ q203) _ (Tropic.Mag.plus _ _ _ _ q211 _ q213)
                          have q215 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q33 1 q15 31 rfl rfl) _ _ (Tropic.spot_intro q13 q33 21 q16 31 rfl rfl) q209 q18 _ q214 (@Tropic.checked q13 q33 _ 31 rfl rfl)
                          have q231 := fun (q229 : ¬Tropic.Good q13 true false q30) => Iff.mp (Tropic.Op.ltNot q13 q23 q24) (HB.lt (Slot.I t)) (@Iff.mpr _ _ (Tropic.Op.leSub q13 q24 q23) (@Tropic.Step.sign_cover q13 q30 q229))
                          have q232 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro q13 q33 34 q30 31 rfl rfl) (Classical.byContradiction q231)
                          have q233 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 34)) q232 2
                          have q253 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q33 _ (@Tropic.Lin.radd q13 q33 _ _ (@Tropic.spot_intro q13 q33 35 _ 31 rfl rfl) q19 _ (Tropic.spot_intro q13 q33 7 q19 31 rfl rfl) q31 _
                            (@Tropic.spot_intro q13 q33 36 q31 31 rfl rfl) (@Tropic.Op.subRow q13 q31 q19))) _ (@Tropic.Lin.rzNeg q13 q33 _ (@Tropic.Lin.radd q13 q33 q32 _ (Tropic.spot_intro q13 q33 37 q32 31 rfl rfl) q31 _
                            (@Tropic.spot_intro q13 q33 36 q31 31 rfl rfl) q7 _ (Tropic.spot_intro q13 q33 17 q7 31 rfl rfl) (@Tropic.Op.subRow q13 q7 q31)))
                          have q332 := Tropic.checked q13 q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 26)) (Tropic.Pack.spot
                            (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 27)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 28)) (Tropic.Pack.spot (Nat.pow 31 29))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 31 30))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 31)) (Tropic.Pack.spot (Nat.pow 31 30))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 31 29)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 27)))))))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 28))))) (Tropic.Pack.swap
                            (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) 1))) 31 rfl rfl
                          have q359 := Tropic.Mag.strong _ _ q14 _ _ _ (Tropic.spot_intro q13 q33 1 q15 31 rfl rfl) _ _ (Tropic.spot_intro q13 q33 2 q9 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_u q3))) q18
                          have q367 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                          have q368 := @Iff.mp (0 < q9) (¬Tropic.Good q13 true true q9) (Tropic.Op.ltNot q13 q59 q9) q367
                          have q374 := fun (q1 : ¬q8 ≤ q10) => have q256 := (fun (q254 : ¬Tropic.Good q13 true false (Tropic.Op.sub q13 q31 q19)) => q1 (@Iff.mpr _ _ (@RTrop.le q4 q8 q10) (@Iff.mpr _ _ (@Tropic.Op.leSub q13 q31 q19)
                            (@Tropic.Step.sign_cover q13 _ q254))) :); have q257 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q13 q33 35 _ 31 rfl rfl) (Classical.byContradiction q256) :); have q258 := (Tropic.Lin.plus _ _ _ _ _
                            (Tropic.Lin.ofZero _ _ true q19 _ q253) (Tropic.Pack.spot (Nat.pow 31 35)) q257 :); have q362 := (fun (q56 : Tropic.Promo q13 true q9 q19) => have q121 := (Tropic.Step.cmp_link _ q38 _ _
                            (Tropic.Step.promo_cmp _ _ _ _ q56) (Tropic.Step.cmp_z _ _ _ _ q17) :); have q122 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q33 7 q19 31 rfl rfl) _ _ (Tropic.spot_intro q13 q33 1 q15 31 rfl rfl)
                            (@Scale.R.mod q4 q10) q121 (Tropic.Mag.rootMark q13 q14) :); have q249 := (fun (q57 : ¬Tropic.Cmp q13 q14 q7 q15) => have q70 := (fun (q68 : Tropic.Good q13 false false q6) =>
                            have q69 := (Tropic.Step.prod_left q13 q6 q25 q7 (Tropic.Op.divRow q13 q6 q24) q68 :); (Tropic.Step.cmp_z _ _ _ _ q57 q69 :) :); have q71 := (Tropic.Mag.ofMul _ _ _ _
                            (Tropic.spot_intro q13 q33 12 q5 31 rfl rfl) _ _ q67 _ _ (Tropic.spot_intro q13 q33 14 q6 31 rfl rfl) rfl q70 :); have q96 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q66 _ q71) _ q95 :);
                            have q97 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q66 _ q64) _ q96 :); have q103 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q33 q66 _ (@Tropic.Mag.ofMul q13 q33 q6 _
                            (Tropic.spot_intro q13 q33 14 q6 31 rfl rfl) q25 _ (Tropic.spot_intro q13 q33 16 q25 31 rfl rfl) q7 _ (@Tropic.spot_intro q13 q33 17 q7 31 rfl rfl) (Tropic.Op.divRow q13 q6 q24)
                            (@Tropic.Step.cmp_z q13 q14 q7 q15 q57))) _ q102 :); have q125 := (fun (q120 : ¬Tropic.Cmp q13 q38 q9 q7) => have q123 := (Tropic.Mag.plus _ _ _ _ q122 _ (@Tropic.Mag.plus q13 q33 q14 _
                            (@Tropic.Mag.weak q13 q33 q14 q38 q9 _ (Tropic.spot_intro q13 q33 2 q9 31 rfl rfl) q19 _ (Tropic.spot_intro q13 q33 7 q19 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q56) (Tropic.Step.cmp_z _ _ _ _ q17)
                            (@Tropic.Mag.twoMark q13 q14)) _ (@Tropic.Mag.strong q13 q33 q14 q38 q7 _ (Tropic.spot_intro q13 q33 17 q7 31 rfl rfl) q9 _ (Tropic.spot_intro q13 q33 2 q9 31 rfl rfl) q120
                            (@Tropic.Step.cmp_z q13 q14 q7 q15 q57))) :); have q124 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q33 1 q15 31 rfl rfl) _ _ (Tropic.spot_intro q13 q33 17 q7 31 rfl rfl) q57 q18 _ q123
                            (@Tropic.checked q13 q33 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q124 :) :); have q126 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q33 2 q9 31 rfl rfl) _ _ (Tropic.spot_intro q13 q33 17 q7 31 rfl rfl)
                            (Classical.byContradiction q125) (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Mag.twoMark q13 q66) :); have q129 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q33 q66 _ (@Tropic.Mag.ofMul q13 q33 q6 _
                            (Tropic.spot_intro q13 q33 14 q6 31 rfl rfl) q25 _ (Tropic.spot_intro q13 q33 16 q25 31 rfl rfl) q7 _ (Tropic.spot_intro q13 q33 17 q7 31 rfl rfl) (Tropic.Op.divRow q13 q6 q24)
                            (@Tropic.Step.cmp_z q13 q14 q7 q15 q57))) _ (Tropic.Mag.times _ _ _ _ q99 2) :); have q130 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 q33 q66 _ (Tropic.Mag.ofUnit _ _ q66 _ q64) _
                            (Tropic.Mag.ofUnit _ _ q66 _ q71)) _ (Tropic.Mag.plus _ _ _ _ q95 _ q129) :); have q178 := (fun (q132 : ¬Tropic.Cmp q13 q38 q5 q22) => have q139 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                            (Tropic.spot_intro q13 q33 9 q22 31 rfl rfl) q132 :); have q140 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q138) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q139 :);
                            have q165 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q164) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q139 :); have q172 := (fun (q163 : ¬Tropic.Good q13 true true q5) =>
                            Tropic.Lin.finish q13 q33 true q5 true (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.spot_intro q13 q33 12 q5 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 26)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 27)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 31 28)) (Tropic.Pack.spot (Nat.pow 31 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 30))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 31))
                            (Tropic.Pack.spot (Nat.pow 31 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 29)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot
                            (Nat.pow 31 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 27))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 26)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 28))))) (Tropic.Lin.plus _ _ _ _ _ q165 _ q170) 0 (@Tropic.checked q13 q33 _ 31 rfl rfl) q163 :); have q173 := (Tropic.Step.prod_sign q13 q5
                            (HPrime.log p) q6 rfl true false (Classical.byContradiction q172) (Classical.byContradiction q157) :); have q174 := (Tropic.Step.prod_sign q13 q6 q25 q7 (Tropic.Op.divRow q13 q6 q24) true false q173
                            (Classical.byContradiction q161) :); have q176 := (fun (q154 : Tropic.Good q13 true false q5) => have q158 := (Tropic.Step.prod_sign q13 q5 (HPrime.log p) q6 rfl false false q154
                            (Classical.byContradiction q157) :); have q162 := (Tropic.Step.prod_sign q13 q6 q25 q7 (Tropic.Op.divRow q13 q6 q24) false false q158 (Classical.byContradiction q161) :); (Tropic.Step.cmp_z _ _ _ _ q57
                            (Tropic.Step.sign_zero _ _ q162 q174) :) :); (Tropic.Lin.finish q13 q33 true q5 false (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.spot_intro q13 q33 12 q5 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 38)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 29)))) (Tropic.Pack.plus
                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 31)) (Tropic.Pack.spot (Nat.pow 31 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 29))))) (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 27)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))
                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 38))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 27)) (Tropic.Pack.spot (Nat.pow 31 30))))) (Tropic.Lin.plus _ _ _ _ _ q140 _ q153) 0
                            (@Tropic.checked q13 q33 _ 31 rfl rfl) q176 :) :); have q182 := (fun (q179 : Tropic.Good q13 false false q5) => have q180 := (Tropic.Step.prod_left q13 q5 (HPrime.log p) q6 rfl q179 :);
                            have q181 := (Tropic.Step.prod_left q13 q6 q25 q7 (Tropic.Op.divRow q13 q6 q24) q180 :); (Tropic.Step.cmp_z _ _ _ _ q57 q181 :) :); have q183 := (Tropic.Mag.weak _ _ _ _ _ _
                            (Tropic.spot_intro q13 q33 12 q5 31 rfl rfl) _ _ (Tropic.spot_intro q13 q33 9 q22 31 rfl rfl) (Classical.byContradiction q178) q182 (Tropic.Mag.twoMark q13 q66) :); have q218 := (fun
                            (q128 : Tropic.Promo q13 true q23 q24) => have q131 := (Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q13 q33 11 q23 31 rfl rfl) _ _ (Tropic.spot_intro q13 q33 15 q24 31 rfl rfl)
                            (Tropic.Step.promo_cmp _ _ _ _ q128) q63 (Tropic.Mag.twoMark q13 q66) :); have q199 := (Tropic.Mag.plus _ _ _ _ q131 _ (Tropic.Mag.plus _ _ _ _ q183 _ q198) :); have q200 := (Tropic.Mag.plus _ _ _ _
                            (@Tropic.Mag.plus q13 q33 q66 _ (Tropic.Mag.times _ _ _ _ q101 2) _ (@Tropic.Mag.plus q13 q33 q66 _ q119 _ q126)) _ q199 :); have q201 := (Tropic.Mag.forceOut _ _ _ _ _ _
                            (Tropic.spot_intro q13 q33 1 q15 31 rfl rfl) _ _ (Tropic.spot_intro q13 q33 2 q9 31 rfl rfl) q17 q18 _ (Tropic.Mag.plus _ _ _ _ q130 _ q200) (@Tropic.checked q13 q33 _ 31 rfl rfl) :);
                            have q216 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q201 q208) q215 :); have q217 := (Tropic.Mag.joinOut _ _ _ _ q216 (@Tropic.Mag.forceOut q13 q33 q66 q65 q15 _
                            (Tropic.spot_intro q13 q33 1 q15 31 rfl rfl) q22 _ (Tropic.spot_intro q13 q33 9 q22 31 rfl rfl) q100 q18 _ (@Tropic.Mag.plus q13 q33 q66 _ (Tropic.Mag.ofUnit _ _ q66 _ q203) _
                            (@Tropic.Mag.plus q13 q33 q66 _ q99 _ q101)) (@Tropic.checked q13 q33 _ 31 rfl rfl)) :); (Tropic.Mag.finish _ _ q217 :) :); have q219 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                            (Tropic.spot_intro q13 q33 15 q24 31 rfl rfl) q218 :); have q224 := (fun (q127 : ¬Tropic.Cmp q13 q38 q23 q29) => have q220 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                            (Tropic.spot_intro q13 q33 33 q29 31 rfl rfl) q127 :); have q221 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) q219 (Tropic.Pack.spot (Nat.pow 31 33)) q220 :);
                            have q222 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q33 _ q23 _ (@Tropic.Lin.rzPlus q13 q33 _ q76 _ (@Tropic.Lin.rzNeg q13 q33 _ q77))) _ q221 :); (Tropic.Lin.finish q13 q33 true q23 true
                            (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.spot_intro q13 q33 11 q23 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 32)) 1) (Tropic.Pack.swap
                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 11)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 33)) (Tropic.Pack.spot (Nat.pow 31 32))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 31 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.spot (Nat.pow 31 33)))) q222 1 (@Tropic.checked q13 q33 _ 31 rfl rfl) (@Iff.mp _ _
                            (Tropic.Op.ltNot q13 q59 q23) (HB.a_pos (Slot.I t))) :) :); have q225 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q33 11 q23 31 rfl rfl) _ _ (Tropic.spot_intro q13 q33 33 q29 31 rfl rfl)
                            (Classical.byContradiction q224) q63 (Tropic.Mag.twoMark q13 q66) :); have q226 := (Tropic.Mag.plus _ _ _ _ q119 _ (Tropic.Mag.plus _ _ _ _ q126 _ q225) :); have q238 := (fun
                            (q236 : Tropic.Good q13 true false q29) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q224) q63 (Tropic.Step.sign_zero _ _ q236 q81) :); have q240 := (fun (q227 : ¬Tropic.Promo q13 true q29 q24) =>
                            have q228 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q33 15 q24 31 rfl rfl) q227 :); have q234 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) q228 _ q233 :);
                            have q235 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q33 _ q29 _ (Tropic.Lin.rzPlus _ _ _ q73 _ q78)) _ q234 :); (Tropic.Lin.finish q13 q33 true q29 false (Tropic.Pack.spot (Nat.pow 31 33))
                            (Tropic.spot_intro q13 q33 33 q29 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 34)) (Tropic.Pack.spot
                            (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 32)) 1) (Tropic.Pack.swap
                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 11)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 33)) (Tropic.Pack.spot (Nat.pow 31 32))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 31 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 34)) 2))) q235 0 (@Tropic.checked q13 q33 _ 31 rfl rfl) q238 :) :);
                            have q241 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q240) :); have q242 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q224) q63 :); have q243 := (Tropic.Mag.weak _ _ _ q38 _ _
                            (Tropic.spot_intro q13 q33 33 q29 31 rfl rfl) _ _ (Tropic.spot_intro q13 q33 15 q24 31 rfl rfl) q241 q242 (Tropic.Mag.twoMark q13 q66) :); have q244 := (Tropic.Mag.plus _ _ _ _ q183 _
                            (Tropic.Mag.plus _ _ _ _ q198 _ q243) :); have q245 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q97 _ q103) _ (Tropic.Mag.plus _ _ _ _ q226 _ q244) :); have q246 := (Tropic.Mag.forceOut _ _ _ _ _ _
                            (Tropic.spot_intro q13 q33 1 q15 31 rfl rfl) _ _ (Tropic.spot_intro q13 q33 2 q9 31 rfl rfl) q17 q18 _ q245 (@Tropic.checked q13 q33 _ 31 rfl rfl) :); have q247 := (Tropic.Mag.joinOut _ _ _ _
                            (Tropic.Mag.joinOut _ _ _ _ q246 q208) q215 :); have q248 := (Tropic.Mag.joinOut _ _ _ _ q247 (@Tropic.Mag.forceOut q13 q33 q66 q65 q15 _ (Tropic.spot_intro q13 q33 1 q15 31 rfl rfl) q22 _
                            (Tropic.spot_intro q13 q33 9 q22 31 rfl rfl) q100 q18 _ (@Tropic.Mag.plus q13 q33 q66 _ (Tropic.Mag.ofUnit _ _ q66 _ q203) _ (@Tropic.Mag.plus q13 q33 q66 _ q99 _ q101))
                            (@Tropic.checked q13 q33 _ 31 rfl rfl)) :); (Tropic.Mag.finish _ _ q248 :) :); have q250 := (Tropic.Op.impApp _ _ (@Scale.res_approx q4 q7) (Classical.byContradiction q249) :); have q251 := (@Iff.mp _
                            (¬Tropic.Cmp q13 q14 q15 q32) (@Iff.refl _) q250 :); have q352 := (fun (q259 : Tropic.Promo q13 true q19 q7) => have q349 := (fun (q260 : Tropic.Cmp q13 q38 q9 q7) =>
                            have q263 := (Tropic.Step.promo_intro _ _ _ _ q260 (Tropic.Step.promo_sign _ _ _ _ q259) :); have q266 := (fun (q262 : Tropic.Good q13 false false q6) => have q264 := (Tropic.Step.prod_left q13 q6 q25 q7
                            (Tropic.Op.divRow q13 q6 q24) q262 :); (Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.promo_cmp _ _ _ _ q263) (Tropic.Step.cmp_z _ _ _ _ q17) q264 :) :); have q267 := (Tropic.Mag.ofMul _ _ _ _
                            (Tropic.spot_intro q13 q33 12 q5 31 rfl rfl) _ _ q67 _ _ (Tropic.spot_intro q13 q33 14 q6 31 rfl rfl) rfl q266 :); have q272 := (fun (q268 : Tropic.Good q13 false false q24) => have q269 := (Iff.mpr
                            (Tropic.Step.inv_good q13 q24 q25 rfl false false) q268 :); have q270 := (Tropic.Step.prod_right _ q6 _ q7 (Tropic.Op.divRow q13 q6 q24) q269 :); (Tropic.Step.cmp_link _ q38 _ _
                            (Tropic.Step.promo_cmp _ _ _ _ q263) (Tropic.Step.cmp_z _ _ _ _ q17) q270 :) :); have q273 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q13 q33 15 q24 31 rfl rfl) _ _
                            (Tropic.spot_intro q13 q33 16 q25 31 rfl rfl) rfl q272 :); have q274 := (Tropic.Mag.ofUnit _ _ q66 _ (Tropic.Mag.negUnit _ _ _ q273) :); have q275 := (Tropic.Mag.plus _ _ _ _
                            (Tropic.Mag.ofUnit _ _ q66 _ q267) _ q274 :); have q276 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q66 _ q64) _ q275 :); have q277 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q33 q66 _
                            (@Tropic.Mag.ofMul q13 q33 q6 _ (Tropic.spot_intro q13 q33 14 q6 31 rfl rfl) q25 _ (Tropic.spot_intro q13 q33 16 q25 31 rfl rfl) q7 _ (Tropic.spot_intro q13 q33 17 q7 31 rfl rfl) (Tropic.Op.divRow q13 q6 q24)
                            (@Tropic.Step.cmp_link q13 q38 q9 q7 (Tropic.Step.promo_cmp _ _ _ _ q263) (Tropic.Step.cmp_z _ _ _ _ q17)))) _ q102 :); have q282 := (fun (q278 : Tropic.Good q13 false false (HPrime.log p)) =>
                            have q279 := (Tropic.Step.prod_right q13 q5 (HPrime.log p) q6 rfl q278 :); have q280 := (Tropic.Step.prod_left q13 q6 q25 q7 (Tropic.Op.divRow q13 q6 q24) q279 :); (Tropic.Step.cmp_link _ q38 _ _
                            (Tropic.Step.promo_cmp _ _ _ _ q263) (Tropic.Step.cmp_z _ _ _ _ q17) q280 :) :); have q283 := (Tropic.Mag.weak _ _ _ _ _ _ q67 _ _ (Tropic.spot_intro q13 q33 1 q15 31 rfl rfl) (@Tropic.Op.impApp _ _
                            (@Settings.on_p q3 p) hp) q282 (@Tropic.Mag.rightMark q13 q66 _ q65 (@Tropic.Mag.rootMark q13 q66)) :); have q284 := (Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q13 q33 2 q9 31 rfl rfl) _ _
                            (Tropic.spot_intro q13 q33 17 q7 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q263) (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Mag.twoMark q13 q66) :); have q288 := (Tropic.Mag.plus _ _ _ _
                            (@Tropic.Mag.ofUnit q13 q33 q66 _ (@Tropic.Mag.ofMul q13 q33 q6 _ (Tropic.spot_intro q13 q33 14 q6 31 rfl rfl) q25 _ (Tropic.spot_intro q13 q33 16 q25 31 rfl rfl) q7 _ (Tropic.spot_intro q13 q33 17 q7 31 rfl rfl)
                            (Tropic.Op.divRow q13 q6 q24) (@Tropic.Step.cmp_link q13 q38 q9 q7 (Tropic.Step.promo_cmp _ _ _ _ q263) (Tropic.Step.cmp_z _ _ _ _ q17)))) _ (Tropic.Mag.times _ _ _ _ q99 2) :);
                            have q289 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 q33 q66 _ (Tropic.Mag.ofUnit _ _ q66 _ q64) _ (Tropic.Mag.ofUnit _ _ q66 _ q267)) _ (Tropic.Mag.plus _ _ _ _ q274 _ q288) :); have q295 := (fun
                            (q291 : Tropic.Good q13 false false q5) => have q292 := (Tropic.Step.prod_left q13 q5 (HPrime.log p) q6 rfl q291 :); have q293 := (Tropic.Step.prod_left q13 q6 q25 q7 (Tropic.Op.divRow q13 q6 q24) q292 :);
                            (Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.promo_cmp _ _ _ _ q263) (Tropic.Step.cmp_z _ _ _ _ q17) q293 :) :); have q313 := (fun (q286 : Tropic.Promo q13 true q23 q24) =>
                            have q290 := (Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q13 q33 11 q23 31 rfl rfl) _ _ (Tropic.spot_intro q13 q33 15 q24 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q286) q63
                            (Tropic.Mag.twoMark q13 q66) :); have q302 := (fun (q287 : Tropic.Cmp q13 q38 q5 q22) => have q296 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q33 12 q5 31 rfl rfl) _ _
                            (Tropic.spot_intro q13 q33 9 q22 31 rfl rfl) q287 q295 (Tropic.Mag.twoMark q13 q66) :); have q297 := (Tropic.Mag.plus _ _ _ _ q290 _ (Tropic.Mag.plus _ _ _ _ q296 _ q198) :); have q298 := (Tropic.Mag.plus _ _ _ _
                            (@Tropic.Mag.plus q13 q33 q66 _ (Tropic.Mag.times _ _ _ _ q101 2) _ (@Tropic.Mag.plus q13 q33 q66 _ q283 _ q284)) _ q297 :); have q299 := (Tropic.Mag.forceOut _ _ _ _ _ _
                            (Tropic.spot_intro q13 q33 1 q15 31 rfl rfl) _ _ (Tropic.spot_intro q13 q33 2 q9 31 rfl rfl) q17 q18 _ (Tropic.Mag.plus _ _ _ _ q289 _ q298) (@Tropic.checked q13 q33 _ 31 rfl rfl) :);
                            have q300 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q299 q208) q215 :); have q301 := (Tropic.Mag.joinOut _ _ _ _ q300 (@Tropic.Mag.forceOut q13 q33 q66 q65 q15 _
                            (Tropic.spot_intro q13 q33 1 q15 31 rfl rfl) q22 _ (Tropic.spot_intro q13 q33 9 q22 31 rfl rfl) q100 q18 _ (@Tropic.Mag.plus q13 q33 q66 _ (Tropic.Mag.ofUnit _ _ q66 _ q203) _
                            (@Tropic.Mag.plus q13 q33 q66 _ q99 _ q101)) (@Tropic.checked q13 q33 _ 31 rfl rfl)) :); (Tropic.Mag.finish _ _ q301 :) :); have q303 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                            (Tropic.spot_intro q13 q33 9 q22 31 rfl rfl) q302 :); have q304 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q164) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q303 :); have q309 := (fun
                            (q307 : ¬Tropic.Good q13 true false q25) => Tropic.Step.promo_sign _ _ _ _ q286 (@Iff.mp _ _ (@Tropic.Step.inv_good q13 q24 q25 rfl _ _) (@Tropic.Step.sign_cover q13 q25 q307)) :); have q311 := (fun
                            (q305 : Tropic.Good q13 true true q5) => have q306 := (Tropic.Step.prod_sign q13 q5 (HPrime.log p) q6 rfl true false q305 (Classical.byContradiction q157) :); have q310 := (Tropic.Step.prod_sign q13 q6 q25 q7
                            (Tropic.Op.divRow q13 q6 q24) true false q306 (Classical.byContradiction q309) :); (Tropic.Step.promo_sign _ _ _ _ q263 q310 :) :); (Tropic.Lin.finish q13 q33 true q5 true (Tropic.Pack.spot (Nat.pow 31 12))
                            (Tropic.spot_intro q13 q33 12 q5 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 26)) (Tropic.Pack.spot
                            (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 27)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 28)) (Tropic.Pack.spot (Nat.pow 31 29))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 31 30))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 31)) (Tropic.Pack.spot (Nat.pow 31 30))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 31 29)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 27)))))))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 28)))))
                            (Tropic.Lin.plus _ _ _ _ _ q304 _ q170) 0 (@Tropic.checked q13 q33 _ 31 rfl rfl) q311 :) :); have q314 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q33 15 q24 31 rfl rfl) q313 :);
                            have q319 := (fun (q285 : ¬Tropic.Cmp q13 q38 q23 q29) => have q315 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q13 q33 33 q29 31 rfl rfl) q285 :); have q316 := (Tropic.Lin.plus _ _ _ _
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) q314 (Tropic.Pack.spot (Nat.pow 31 33)) q315 :); have q317 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q33 _ q23 _
                            (@Tropic.Lin.rzPlus q13 q33 _ q76 _ (@Tropic.Lin.rzNeg q13 q33 _ q77))) _ q316 :); (Tropic.Lin.finish q13 q33 true q23 true (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.spot_intro q13 q33 11 q23 31 rfl rfl)
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 32)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 11)) 2))) (Tropic.Pack.swap
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 33)) (Tropic.Pack.spot (Nat.pow 31 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.spot (Nat.pow 31 33)))) q317 1 (@Tropic.checked q13 q33 _ 31 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q13 q59 q23) (HB.a_pos (Slot.I t))) :) :);
                            have q320 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q33 11 q23 31 rfl rfl) _ _ (Tropic.spot_intro q13 q33 33 q29 31 rfl rfl) (Classical.byContradiction q319) q63 (Tropic.Mag.twoMark q13 q66) :);
                            have q321 := (Tropic.Mag.plus _ _ _ _ q283 _ (Tropic.Mag.plus _ _ _ _ q284 _ q320) :); have q341 := (fun (q261 : Tropic.Promo q13 true q29 q24) => have q327 := (fun (q325 : ¬Tropic.Good q13 true false q25) =>
                            Tropic.Step.promo_sign _ _ _ _ q261 (@Iff.mp _ _ (@Tropic.Step.inv_good q13 q24 q25 rfl _ _) (@Tropic.Step.sign_cover q13 q25 q325)) :); have q329 := (fun (q323 : Tropic.Good q13 true true q5) =>
                            have q324 := (Tropic.Step.prod_sign q13 q5 (HPrime.log p) q6 rfl true false q323 (Classical.byContradiction q157) :); have q328 := (Tropic.Step.prod_sign q13 q6 q25 q7
                            (Tropic.Op.divRow q13 q6 q24) true false q324 (Classical.byContradiction q327) :); (Tropic.Step.promo_sign _ _ _ _ q263 q328 :) :); have q334 := (fun (q322 : ¬Tropic.Cmp q13 q38 q5 q22) =>
                            have q330 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q33 9 q22 31 rfl rfl) q322 :); have q331 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q164) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 31 9))) q330 :); (Tropic.Lin.finish q13 q33 true q5 true (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.spot_intro q13 q33 12 q5 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 26)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 27))))
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 28)) (Tropic.Pack.spot (Nat.pow 31 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 30))))) (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 31)) (Tropic.Pack.spot (Nat.pow 31 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 29)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 27))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.plus
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 28))))) (Tropic.Lin.plus _ _ _ _ _ q331 _ q170) 0 q332 q329 :) :); have q335 := (Tropic.Mag.weak _ _ _ _ _ _
                            (Tropic.spot_intro q13 q33 12 q5 31 rfl rfl) _ _ (Tropic.spot_intro q13 q33 9 q22 31 rfl rfl) (Classical.byContradiction q334) q295 (Tropic.Mag.twoMark q13 q66) :); have q336 := (Tropic.Mag.plus _ _ _ _ q335 _
                            (@Tropic.Mag.plus q13 q33 q66 _ q198 _ (@Tropic.Mag.weak q13 q33 q66 q38 q29 _ (Tropic.spot_intro q13 q33 33 q29 31 rfl rfl) q24 _ (Tropic.spot_intro q13 q33 15 q24 31 rfl rfl)
                            (@Tropic.Step.promo_cmp q13 q29 q24 _ q261) (@Tropic.Step.cmp_link q13 q38 q23 q29 (Classical.byContradiction q319) q63) (Tropic.Mag.twoMark q13 q66))) :); have q337 := (Tropic.Mag.plus _ _ _ _
                            (Tropic.Mag.plus _ _ _ _ q276 _ q277) _ (Tropic.Mag.plus _ _ _ _ q321 _ q336) :); have q338 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q33 1 q15 31 rfl rfl) _ _
                            (Tropic.spot_intro q13 q33 2 q9 31 rfl rfl) q17 q18 _ q337 (@Tropic.checked q13 q33 _ 31 rfl rfl) :); have q339 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q338 q208) q215 :);
                            have q340 := (Tropic.Mag.joinOut _ _ _ _ q339 (@Tropic.Mag.forceOut q13 q33 q66 q65 q15 _ (Tropic.spot_intro q13 q33 1 q15 31 rfl rfl) q22 _ (Tropic.spot_intro q13 q33 9 q22 31 rfl rfl) q100 q18 _
                            (@Tropic.Mag.plus q13 q33 q66 _ (Tropic.Mag.ofUnit _ _ q66 _ q203) _ (@Tropic.Mag.plus q13 q33 q66 _ q99 _ q101)) (@Tropic.checked q13 q33 _ 31 rfl rfl)) :); (Tropic.Mag.finish _ _ q340 :) :);
                            have q342 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q33 15 q24 31 rfl rfl) q341 :); have q343 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) q342 _ q233 :);
                            have q344 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q33 _ q29 _ (Tropic.Lin.rzPlus _ _ _ q73 _ q78)) _ q343 :); have q347 := (fun (q345 : Tropic.Good q13 true false q29) =>
                            Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q319) q63 (Tropic.Step.sign_zero _ _ q345 q81) :); (Tropic.Lin.finish q13 q33 true q29 false (Tropic.Pack.spot (Nat.pow 31 33))
                            (Tropic.spot_intro q13 q33 33 q29 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 34)) (Tropic.Pack.spot
                            (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 32)) 1) (Tropic.Pack.swap
                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 11)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 33)) (Tropic.Pack.spot (Nat.pow 31 32))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 31 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 34)) 2))) q344 0 (@Tropic.checked q13 q33 _ 31 rfl rfl) q347 :) :);
                            have q350 := (Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.promo_cmp _ _ _ _ q259) q121 :); have q351 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q33 17 q7 31 rfl rfl) _ _
                            (Tropic.spot_intro q13 q33 2 q9 31 rfl rfl) q349 q350 _ (@Tropic.Mag.plus q13 q33 q38 _ (@Tropic.Mag.weak q13 q33 q38 q38 q9 _ (Tropic.spot_intro q13 q33 2 q9 31 rfl rfl) q19 _
                            (Tropic.spot_intro q13 q33 7 q19 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q56) (Tropic.Step.cmp_z _ _ _ _ q17) (@Tropic.Mag.rootMark q13 q38)) _ (@Tropic.Mag.weak q13 q33 q38 q38 q19 _
                            (Tropic.spot_intro q13 q33 7 q19 31 rfl rfl) q7 _ (Tropic.spot_intro q13 q33 17 q7 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q259) q121 (@Tropic.Mag.rootMark q13 q38))) (@Tropic.checked q13 q33 _ 31 rfl rfl) :);
                            (Tropic.Mag.finish _ _ q351 :) :); have q353 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q33 17 q7 31 rfl rfl) q352 :); have q357 := (fun (q252 : ¬Tropic.Promo q13 false q19 q32) =>
                            have q354 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q33 37 q32 31 rfl rfl) q252 :); have q355 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17))) q353
                            (Tropic.Pack.spot (Nat.pow 31 37)) q354 :); (Tropic.Lin.finish q13 q33 true q19 true (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.spot_intro q13 q33 7 q19 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 35)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 36)))))
                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 37)) (Tropic.Pack.spot (Nat.pow 31 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17)))))) (Tropic.Pack.spot
                            (Nat.pow 31 35))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.spot (Nat.pow 31 37)))) (Tropic.Lin.plus _ _ _ _ _ q258 _ q355) 0 (@Tropic.checked q13 q33 _ 31 rfl rfl)
                            (Tropic.Step.promo_sign _ _ _ _ q56) :) :); have q358 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q357) :); have q360 := (Tropic.Mag.plus _ _ _ _ q359 _ (@Tropic.Mag.plus q13 q33 q14 _
                            (@Tropic.Mag.weak q13 q33 q14 q38 q9 _ (Tropic.spot_intro q13 q33 2 q9 31 rfl rfl) q19 _ (Tropic.spot_intro q13 q33 7 q19 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q56) (Tropic.Step.cmp_z _ _ _ _ q17)
                            (@Tropic.Mag.twoMark q13 q14)) _ (@Tropic.Mag.weak q13 q33 q14 q38 q19 _ (Tropic.spot_intro q13 q33 7 q19 31 rfl rfl) q32 _ (Tropic.spot_intro q13 q33 37 q32 31 rfl rfl) q358 q121
                            (@Tropic.Mag.twoMark q13 q14))) :); have q361 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q33 37 q32 31 rfl rfl) _ _ (Tropic.spot_intro q13 q33 1 q15 31 rfl rfl) q251
                            (Tropic.Step.cmp_link _ q38 _ _ q358 q121) _ q360 (@Tropic.checked q13 q33 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q361 :) :); have q363 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                            (Tropic.spot_intro q13 q33 7 q19 31 rfl rfl) q362 :); have q370 := (fun (q55 : ¬Tropic.Promo q13 true q9 q20) => have q364 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                            (Tropic.spot_intro q13 q33 0 q20 31 rfl rfl) q55 :); have q365 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) q363 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q364 :);
                            have q366 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q33 _ q9 _ (@Tropic.Lin.radd q13 q33 q20 _ (@Tropic.spot_intro q13 q33 0 q20 31 rfl rfl) q19 _ (@Tropic.spot_intro q13 q33 7 q19 31 rfl rfl) q9 _
                            (Tropic.spot_intro q13 q33 2 q9 31 rfl rfl) (@Tropic.Op.subRow q13 q9 q19))) _ q365 :); (Tropic.Lin.finish q13 q33 true q9 true (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q13 q33 2 q9 31 rfl rfl)
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))))) q366 0 (@Tropic.checked q13 q33 _ 31 rfl rfl) q368 :) :); have q371 := (Tropic.Step.promo_cmp _ _ _ _
                            (Classical.byContradiction q370) :); have q372 := (Tropic.Step.cmp_link _ q38 _ _ q371 (Tropic.Step.cmp_z _ _ _ _ q17) :); have q373 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 31 rfl rfl) _ _
                            (@Tropic.spot_intro _ _ 1 _ 31 rfl rfl) q54 q372 _ (@Tropic.Mag.plus q13 q33 q14 _ q359 _ (@Tropic.Mag.weak q13 q33 q14 q38 q9 _ (Tropic.spot_intro q13 q33 2 q9 31 rfl rfl) q20 _
                            (Tropic.spot_intro q13 q33 0 q20 31 rfl rfl) q371 (Tropic.Step.cmp_z _ _ _ _ q17) (@Tropic.Mag.twoMark q13 q14))) (@Tropic.checked q13 q33 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q373 :)
                          exact Classical.byContradiction q374))
    ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans (z.lo_ker_layer h lw wi))

end Span

end OAI.NumberTheory.RankCircuits.Square
