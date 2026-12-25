-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: install on a fair Boat. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Install.Casting
public import OAI.NumberTheory.RankCircuits.Rectangle.Eval
public import OAI.NumberTheory.RankCircuits.Rectangle.Mail.Light
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Lift
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Hold
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Wide
public import OAI.NumberTheory.RankCircuits.Rectangle.Slice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Boat

open HX Flow
set_option synthInstance.maxSize 4096

variable [PrismAPI] (z : Boat) [Fair z]

open HX.Obj

omit [PrismAPI] in
lemma kernel_zone {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : C.Obj} {f : X ⟶ₕ Y}
    (h : f.Surjective) (d : X.den = ⊥) :
    f.ker.zone.dim = X.dim - Y.dim := by
  have a := f.dim_ker_add_range
  rw [h.range, Sub.dim_top, Sub.dim, d, Zone.dim_bot, sub_zero] at a
  exact eq_sub_of_add_eq a

lemma kern {s p x} (hs : z.Live s) (hp : z.Has p) (hx : z.Wide x) :
    (z.launch₂ s p x).ker.zone = z.red₂ p (z.ev s x).ker.zone := by
  apply Eq.symm
  apply Zone.eq_of_le_of_dim_ge
  · exact z.launch₂_kernel hp hs hx.width
  · have r := (z.free_red₂ hp (z.ev s x).ker.zone).dim
    rw [Zone.dim_obj] at r
    rw [r, kernel_zone (z.ev_surj_large hs hx.width (by (set_option backward.isDefEq.respectTransparency false in
                                                         rename_i qi1 _
                                                         let q2 := z.toParams
                                                         let q3 := q2.toSettings
                                                         let q4 := Scale.v q3.sharp
                                                         have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                         let q8 := Tropic.Step.two q7
                                                         let q9 := Params.floorWide q2
                                                         let q10 := Tropic.Step.one q7
                                                         let q11 := Tropic.Op.sub q7 q9 q10
                                                         let q12 := max (Slot.mu s - x) 0
                                                         let q13 := Tropic.Step.zero q7
                                                         let q14 := HB.ell (Slot.I s)
                                                         let q15 := Tropic.Op.sub q7 q10 q14
                                                         let q16 := Params.slotCap q2
                                                         have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                         let q18 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Op.sub q7 q12 q13) fun h => q13)
                                                                                            (Tropic.fork q7 2 (fun h => q12) (Tropic.fork q7 3 (fun h => Slot.mu s - x) fun h => x))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h =>
                                                                                            Slot.t s * Slot.ell s) fun h => Tropic.Op.sub q7 q12 (Slot.mu s - x)) (Tropic.fork q7 7 (fun h => Tropic.Op.sub q7 q9 x) (Tropic.fork q7 8 (fun h =>
                                                                                            q9) fun h => q15)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => q14) fun h => q10) (Tropic.fork q7 12 (fun h => q11)
                                                           (Tropic.fork q7 13 (fun h => Tropic.Op.sub q7 (Slot.t s) q16) fun h => q16))) (Tropic.fork q7 17 (Tropic.fork q7 15 (fun h => Slot.t s) (Tropic.fork q7 16 (fun h =>
                                                           Tropic.Step.cost q7 q16) fun h => HPrime.log p)) (Tropic.fork q7 18 (fun h => Tropic.Op.inv q7 2) (Tropic.fork q7 19 (fun h => 1 / 2) fun h => Tropic.Op.sub q7 (1 / 2)
                                                           (HPrime.log p))))) }
                                                         have q19 := Tropic.spot_intro q7 q18 3 (Slot.mu s - x) 23 rfl rfl
                                                         have q20 := Tropic.spot_intro q7 q18 5 (Slot.t s * Slot.ell s) 23 rfl rfl
                                                         have q21 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro q7 q18 4 x 23 rfl rfl) _ _ q20 (Tropic.Op.subRow q7 (Slot.t s * Slot.ell s) x)
                                                         have q22 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q18 6 _ 23 rfl rfl) _ _ q19 _ _ (Tropic.spot_intro q7 q18 2 q12 23 rfl rfl) (Tropic.Op.subRow q7 q12 (Slot.mu s - x))
                                                         have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ q22
                                                         have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 q15 _ (@Tropic.spot_intro q7 q18 9 q15 23 rfl rfl) q14 _
                                                           (@Tropic.spot_intro q7 q18 10 q14 23 rfl rfl) q10 _ (@Tropic.spot_intro q7 q18 11 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q14))) _ (@Tropic.Lin.rzNeg q7 q18 _
                                                           (@Tropic.Lin.radd q7 q18 q11 _ (@Tropic.spot_intro q7 q18 12 q11 23 rfl rfl) q10 _ (@Tropic.spot_intro q7 q18 11 q10 23 rfl rfl) q9 _ (@Tropic.spot_intro q7 q18 8 q9 23 rfl rfl)
                                                           (@Tropic.Op.subRow q7 q9 q10)))
                                                         have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 7 _ 23 rfl rfl) x _ (Tropic.spot_intro q7 q18 4 x 23 rfl rfl) q9 _
                                                           (@Tropic.spot_intro q7 q18 8 q9 23 rfl rfl) (@Tropic.Op.subRow q7 q9 x)) _ q24
                                                         have q26 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
                                                         have q29 := fun (q27 : ¬Tropic.Good q7 true false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q7 true true q14) (Tropic.Op.ltNot q7 q13 q14) (HB.ell_pos (Slot.I s))
                                                           (Tropic.Step.sign_cover _ _ q27)
                                                         have q30 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q18 10 q14 23 rfl rfl) (Classical.byContradiction q29)
                                                         have q32 := @Iff.mp _ (¬Tropic.Cmp q7 q16 q9 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                         let q33 := Scale.v q3.u
                                                         let q34 := q3.bar
                                                         have q35 := @Iff.mp _ (¬Tropic.Cmp q7 q33 q34 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                         have q36 := Tropic.Step.cmp_link q7 (Scale.v q3.r) q34 q10 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q35)
                                                         have q37 := Tropic.spot_intro q7 q18 15 (Slot.t s) 23 rfl rfl
                                                         have q40 := fun (q38 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q13 (Slot.t s)) (Slot.t_pos s)
                                                           (Tropic.Step.of_zero q7 (Slot.t s) true q38)
                                                         have q43 := fun (q41 : Tropic.Good q7 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q7 true true q14) (Tropic.Op.ltNot q7 q13 q14) (HB.ell_pos (Slot.I s))
                                                           (Tropic.Step.of_zero q7 q14 true q41)
                                                         have q44 := Tropic.Step.prod_nz q7 (Slot.t s) q14 (Slot.t s * Slot.ell s) rfl q40 q43
                                                         have q45 := Tropic.Mag.ofMul _ _ _ _ q37 _ _ (Tropic.spot_intro q7 q18 10 q14 23 rfl rfl) _ _ q20 rfl q44
                                                         have q46 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 q16 q33) _ q45
                                                         have q47 := Tropic.Mag.plus _ _ _ _ q46 _ (@Tropic.Mag.marked q7 q18 _ q16 _ (@Tropic.spot_intro q7 q18 16 _ 23 rfl rfl) (@Tropic.Mag.leftMark q7 _ q16 q33
                                                           (@Tropic.Mag.rootMark q7 _)))
                                                         have q48 := @Iff.mp _ (¬Tropic.Cmp q7 q33 q16 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                         have q49 := Tropic.spot_intro q7 q18 16 (Tropic.Step.cost q7 q16) 23 rfl rfl
                                                         have q50 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q16 q33)
                                                         have q51 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q18 14 q16 23 rfl rfl) _ _ q49 (Tropic.Step.cost_lb q7 q16) (Tropic.Step.cmp_z _ _ _ _ q48) q50
                                                         have q52 := Tropic.spot_intro q7 q18 17 (HPrime.log p) 23 rfl rfl
                                                         have q54 := Tropic.spot_intro q7 q18 18 (Tropic.Op.inv q7 2) 23 rfl rfl
                                                         have q55 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                                                         have q56 := Tropic.Lin.rscale _ _ _ _ q54 _ _ (Tropic.spot_intro q7 q18 11 q10 23 rfl rfl) _ _ q55
                                                         have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 q15 _ (@Tropic.spot_intro q7 q18 9 q15 23 rfl rfl) q14 _
                                                           (Tropic.spot_intro q7 q18 10 q14 23 rfl rfl) q10 _ (Tropic.spot_intro q7 q18 11 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q14))) _ q56
                                                         have q58 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q7 q10 2) (Tropic.Op.oneRow q7)
                                                         have q59 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q18 19 (1 / 2) 23 rfl rfl) _ _ q54 _ _ q58
                                                         have q60 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q59 2) _ (@Tropic.Lin.rzTimes q7 q18 _ (@Tropic.Lin.radd q7 q18 _ _
                                                           (@Tropic.spot_intro q7 q18 20 _ 23 rfl rfl) _ _ q52 _ _ (Tropic.spot_intro q7 q18 19 (1 / 2) 23 rfl rfl) (@Tropic.Op.subRow q7 _ _)) 2)
                                                         have q61 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q57 _ q60)
                                                         have q64 := fun (q62 : ¬Tropic.Good q7 true false q15) => @Iff.mp (q14 < 1) _ (Tropic.Op.ltNot q7 q14 q10) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q10 q14)
                                                           (@Tropic.Step.sign_cover q7 q15 q62))
                                                         have q65 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q7 q18 9 q15 23 rfl rfl) (Classical.byContradiction q64)
                                                         have q66 := Tropic.Lin.plus _ _ _ _ _ q61 (Tropic.Pack.spot (Nat.pow 23 9)) q65
                                                         have q68 := Tropic.spot_intro q7 q18 20 (Tropic.Op.sub q7 (1 / 2) (HPrime.log p)) 23 rfl rfl
                                                         have q69 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q7 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                                         have q70 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q68 q69) 2
                                                         have q73 := fun (q53 : ¬Tropic.Promo q7 true q14 (HPrime.log p)) => have q67 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17)))
                                                           (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q52 q53) 2 :); have q71 := (Tropic.Lin.plus _ _ _ _ _ q66 _ (Tropic.Lin.plus _ _ _ _ _ q67 _ q70) :);
                                                           (Tropic.Lin.finish q7 q18 true q14 true (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q7 q18 10 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 23 11))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 18)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1))))
                                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                              (Nat.pow 23 18)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 20)) (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 23 19)))) 2))) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) 2)
                                                              (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))) 2))) q71 0 (@Tropic.checked q7 q18 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q13 q14) (HB.ell_pos
                                                           (Slot.I s))) :)
                                                         have q74 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q73)
                                                         have q75 := Tropic.Mag.weak _ _ _ _ _ _ q52 _ _ (Tropic.spot_intro q7 q18 11 q10 23 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q8 _ _ q74 q43)
                                                           (@Tropic.Mag.rightMark q7 _ q16 q33 (@Tropic.Mag.rootMark q7 _))
                                                         have q76 := Tropic.Mag.plus _ _ _ _ q47 _ (Tropic.Mag.plus _ _ _ _ q51 _ q75)
                                                         have q79 := @Iff.mp _ (¬Tropic.Cmp q7 q33 q9 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                         have q83 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q18 _ q16 _ q49 (@Tropic.Mag.leftMark q7 _ q16 q33 (@Tropic.Mag.rootMark q7 _))) _ q51
                                                         have q84 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofOne q7 q18 _ (Tropic.spot_intro q7 q18 11 q10 23 rfl rfl))) _ q83
                                                         have q85 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 11 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 14 q16 23 rfl rfl) q48 q36 _ q84
                                                           (@Tropic.checked q7 q18 _ 23 rfl rfl)
                                                         have q87 := fun (q78 : Tropic.Cmp q7 q8 q9 q14) => have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 8 q9 23 rfl rfl) _ _
                                                           (Tropic.spot_intro q7 q18 10 q14 23 rfl rfl) q78 (Tropic.Step.cmp_z _ _ _ _ q79) q50 :); have q81 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q18 _ q8 q14 _
                                                           (Tropic.spot_intro q7 q18 10 q14 23 rfl rfl) _ _ q52 q74 q43 q50) _ q80 :); have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 11 q10 23 rfl rfl) _ _
                                                           (Tropic.spot_intro q7 q18 8 q9 23 rfl rfl) q32 q36 _ (Tropic.Mag.plus _ _ _ _ q75 _ q81) (@Tropic.checked q7 q18 _ 23 rfl rfl) :);
                                                           (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q82 q85) :)
                                                         have q88 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q18 10 q14 23 rfl rfl) q87
                                                         have q89 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q18 _ q9 _ q24) (Tropic.Pack.spot (Nat.pow 23 10)) q88
                                                         have q92 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 q15 _ (Tropic.spot_intro q7 q18 9 q15 23 rfl rfl) q14 _
                                                           (Tropic.spot_intro q7 q18 10 q14 23 rfl rfl) q10 _ (Tropic.spot_intro q7 q18 11 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q14)))
                                                         have q94 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q7 q18 10 q14 23 rfl rfl) (Classical.byContradiction q29)
                                                         have q98 := fun (q96 : Tropic.Good q7 true true q15) => @Iff.mp (q14 < 1) _ (Tropic.Op.ltNot q7 q14 q10) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q10 q14) q96)
                                                         have q100 := fun (q91 : ¬Tropic.Cmp q7 q8 q15 q10) => have q93 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q18 11 q10 23 rfl rfl) q91 :);
                                                           have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q93 (Tropic.Pack.spot (Nat.pow 23 10)) q94 :);
                                                           (Tropic.Lin.finish q7 q18 true q15 true (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q7 q18 9 q15 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.plus
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Lin.plus _ _ _ _ _ q92 _ q95) 0 (@Tropic.checked q7 q18 _ 23 rfl rfl) q98 :)
                                                         have q104 := fun (q101 : Tropic.Good q7 false false q15) => have q102 := (@Iff.mpr _ (Tropic.Good q7 true true q15) (Tropic.Op.leSub q7 q10 q14)
                                                           (Tropic.Step.of_zero _ _ true q101) :); (@Iff.mp (q14 < 1) _ (Tropic.Op.ltNot q7 q14 q10) (Slot.ell_lt s) q102 :)
                                                         have q105 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 9 q15 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 11 q10 23 rfl rfl) (Classical.byContradiction q100) q104
                                                           (Tropic.Mag.twoMark q7 q16)
                                                         have q108 := fun (q90 : Tropic.Cmp q7 q8 q9 q15) => have q106 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 8 q9 23 rfl rfl) _ _
                                                           (Tropic.spot_intro q7 q18 9 q15 23 rfl rfl) q90 (Tropic.Step.cmp_z _ _ _ _ q79) (Tropic.Mag.twoMark q7 q16) :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                           (Tropic.spot_intro q7 q18 11 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 8 q9 23 rfl rfl) q32 q36 _ (Tropic.Mag.plus _ _ _ _ q105 _ q106) (@Tropic.checked q7 q18 _ 23 rfl rfl) :);
                                                           (Tropic.Mag.finish _ _ q107 :)
                                                         have q109 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q18 9 q15 23 rfl rfl) q108
                                                         have q113 := fun (q77 : ¬Tropic.Cmp q7 q8 q9 q11) => have q110 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q18 12 q11 23 rfl rfl) q77 :);
                                                           have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q109 (Tropic.Pack.spot (Nat.pow 23 12)) q110 :);
                                                           (Tropic.Lin.finish q7 q18 false q9 false (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q7 q18 8 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 23 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 23 8)))))) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 12))))
                                                              (Tropic.Lin.plus _ _ _ _ _ q89 _ q111) 0 (@Tropic.checked q7 q18 _ 23 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q79) :)
                                                         have q114 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 8 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 12 q11 23 rfl rfl) (Classical.byContradiction q113)
                                                           (Tropic.Step.cmp_z _ _ _ _ q79) q50
                                                         have q115 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q18 _ q8 q14 _ (Tropic.spot_intro q7 q18 10 q14 23 rfl rfl) _ _ q52 q74 q43 q50) _ q114
                                                         have q119 := fun (q116 : Tropic.Good q7 false false q11) => have q117 := (@Iff.mpr _ (Tropic.Good q7 true true q11) (Tropic.Op.leSub q7 q9 q10) (Tropic.Step.of_zero _ _ true q116) :);
                                                           (@Iff.mp (1 < q9) _ (Tropic.Op.ltNot q7 q10 q9) (And.left (Params.gaps_floorWide q2)) q117 :)
                                                         have q123 := Tropic.spot_intro q7 q18 13 (Tropic.Op.sub q7 (Slot.t s) q16) 23 rfl rfl
                                                         have q124 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Slot.t s) q16)) (Tropic.Op.leSub q7 (Slot.t s) q16) (@And.right _ _ (@And.right _ _ hs))
                                                         have q125 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q123 q124
                                                         have q129 := fun (q121 : ¬Tropic.Promo q7 true (Slot.t s) q16) => have q122 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q18 14 q16 23 rfl rfl) q121 :);
                                                           have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q122 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q125 :);
                                                           have q127 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q18 _ _ _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 13 _ 23 rfl rfl) q16 _
                                                           (Tropic.spot_intro q7 q18 14 q16 23 rfl rfl) _ _ q37 (@Tropic.Op.subRow q7 _ q16))) _ q126 :);
                                                           (Tropic.Lin.finish q7 q18 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 23 15)) q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13))
                                                              (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) q127 0 (@Tropic.checked q7 q18 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q13 (Slot.t s)) (Slot.t_pos s)) :)
                                                         have q130 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q129)
                                                         have q131 := Tropic.Mag.weak _ _ _ q8 _ _ q37 _ _ (Tropic.spot_intro q7 q18 14 q16 23 rfl rfl) q130 q40 q50
                                                         have q135 := fun (q31 : Tropic.Cmp q7 q8 q11 (Slot.t s * Slot.ell s)) => have q120 := (Tropic.Mag.weak _ _ _ _ _ _
                                                           (Tropic.spot_intro q7 q18 12 q11 23 rfl rfl) _ _ q20 q31 q119 q50 :); have q132 := (Tropic.Mag.plus _ _ _ _ q115 _ (Tropic.Mag.plus _ _ _ _ q120 _ q131) :);
                                                           have q133 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 11 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 8 q9 23 rfl rfl) q32 q36 _
                                                           (Tropic.Mag.plus _ _ _ _ q76 _ q132) (@Tropic.checked q7 q18 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q133 q85) :)
                                                         have q136 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q20 q135)
                                                         have q139 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 0 _ 23 rfl rfl) q13 _
                                                           (@Tropic.spot_intro q7 q18 1 q13 23 rfl rfl) q12 _ (Tropic.spot_intro q7 q18 2 q12 23 rfl rfl) (@Tropic.Op.subRow q7 q12 q13)))
                                                         have q140 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13)
                                                         have q141 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q7 q18 1 q13 23 rfl rfl) q140
                                                         have q142 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q7 q18 0 _ 23 rfl rfl) (Tropic.Op.maxY q7 (Slot.mu s - x) q13)
                                                         have q143 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 1)) q141 (Tropic.Pack.spot (Nat.pow 23 0)) q142
                                                         have q145 := fun (q138 : ¬Tropic.Good q7 true false q12) => Tropic.Lin.finish q7 q18 true q12 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q7 q18 2 q12 23 rfl rfl)
                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q139 _ q143) 0
                                                           (@Tropic.checked q7 q18 _ 23 rfl rfl) q138
                                                         have q147 := fun (q137 : Tropic.Promo q7 false q11 q12) => Tropic.Step.promo_sign _ _ _ _ q137 (Classical.byContradiction q145)
                                                         have q148 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q18 2 q12 23 rfl rfl) q147
                                                         have q151 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q18 9 q15 23 rfl rfl) (Classical.byContradiction q64)
                                                         have q152 := Tropic.spot_intro q7 q18 7 (Tropic.Op.sub q7 q9 x) 23 rfl rfl
                                                         have q153 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q9 x)) (Tropic.Op.leSub q7 q9 x) (@And.right _ _ hx)
                                                         have q154 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q152 q153) (Tropic.Pack.spot (Nat.pow 23 9)) q151
                                                         have q158 := fun (q156 : Tropic.Good q7 true true q11) => @Iff.mp (1 < q9) _ (Tropic.Op.ltNot q7 q10 q9) (And.left (Params.gaps_floorWide q2)) (@Iff.mpr _ _
                                                           (Tropic.Op.leSub q7 q9 q10) q156)
                                                         have q160 := fun (q5 : ¬Tropic.Cmp q7 q8 q11 (Tropic.Op.sub q7 q12 (Slot.mu s - x))) => have q149 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                           (@Tropic.spot_intro q7 q18 6 _ 23 rfl rfl) q5 :); have q150 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) q148 (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 23 6))) q149 :); have q155 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q26 _ q136) _ (Tropic.Lin.plus _ _ _ _ _ q150 _ q154) :);
                                                           (Tropic.Lin.finish q7 q18 true q11 true (Tropic.Pack.spot (Nat.pow 23 12)) (@Tropic.spot_intro q7 _ 12 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))
                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 23 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 23 8)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))
                                                              (Tropic.Pack.spot (Nat.pow 23 9))))) q155 0 (@Tropic.checked q7 q18 _ 23 rfl rfl) q158 :)
                                                         have q161 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q160) q119
                                                         have q162 := Tropic.Step.of_zero _ (Tropic.Op.sub q7 q12 q13) true (Tropic.Op.maxComp q7 (Slot.mu s - x) q13 q161)
                                                         have q163 := Tropic.spot_intro q7 q18 0 (Tropic.Op.sub q7 q12 q13) 23 rfl rfl
                                                         have q164 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13)
                                                         have q165 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q7 q18 1 q13 23 rfl rfl) q164
                                                         have q166 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q165 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))
                                                           (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q163 q162)
                                                         have q167 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.radd q7 q18 _ _ q163 q13 _ (Tropic.spot_intro q7 q18 1 q13 23 rfl rfl) q12 _ (Tropic.spot_intro q7 q18 2 q12 23 rfl rfl)
                                                           (@Tropic.Op.subRow q7 q12 q13))
                                                         have q175 := fun (q1 : ¬AlmostLE q4 (Slot.mu s) x) => have q170 := (fun (q169 : ¬Tropic.Cmp q7 q4 q10 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q169) :); have q173 := (fun
                                                           (q168 : Tropic.Good q7 true true q12) => have q171 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q145) q168 :); (Tropic.Step.cmp_link _ _ _ _
                                                           (Classical.byContradiction q170) q36 q171 :) :); (Tropic.Lin.finish q7 q18 true q12 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro _ _ 2 _ 23 rfl rfl) (Tropic.Pack.plus
                                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                                                                                               (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                                                                                               (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Lin.plus _ _ _ _ _ q167 _ q166) 0 (@Tropic.checked q7 q18 _ 23 rfl rfl) q173 :)
                                                         exact Classical.byContradiction q175))) rfl,
      kernel_zone (z.launch₂_full hp hs hx) rfl, (z.free_hull₂ hp hs).dim,
      z.dim_V_mass hx.width, z.dim_X_mass hs]
    change (z.V₂ x p).dim - _ ≤ _
    rw [(z.free_V₂_mass hp hx.width).dim, mul_sub]

open Classical
lemma trays : TrayPage z.press where
  free_Y₂_mass s p := z.free_hull₂ p s
  ey₂_wide s p x := ⟨z.launch₂_full p s x, kern z s p x⟩
  roll_le_tray s p q := z.roll_basket p s q
  pour_surj s p q := z.drain_surj p s q
  pour_ker s p q := z.drain_ker p s q
  tray_unwind s p q := z.basket_unwind p s q
  tray_dim_mass {i v k m} s p q a := by
    apply ((div_eq_iff z.unit_pos.ne').mp (z.basket_dim p s q a)).trans
    change _ = 3*z.B/2*(z.unit*z.G.res i.mu) + z.unit*z.wharf i v m -
      if v = z.q then z.unit*z.G.res (z.fare z.q k * i.nu) else 0
    split <;> ring
  pour_sub s p q a b h := z.drain_change p s q a b (flies_iff.mp h)
  ey₂_vy₂ s p := z.launch_iy₂ p s
  res₂_ey₂ s l p x := z.clip_launch₂ p s x.strip l
  pour_res s l p q a := z.drain_res p s q a l
  pour_ver s p q a b ok h := z.drain_ver p s q a b ok (flies_iff.mp h)
  pour_ey s p q x := z.drain_launch p s q x.strip
  pour_more s p q r a := z.drain_more p s q a r

end Boat
end OAI.NumberTheory.RankCircuits.Square
