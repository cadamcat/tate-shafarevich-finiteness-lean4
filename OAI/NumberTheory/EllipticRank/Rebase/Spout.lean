-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Rebase.Calibration
public import OAI.NumberTheory.EllipticRank.Rebase.Hem

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

theorem scope {s p x} (hs : z.Live s) (hp : z.Has p) (hx : b.paper.Wide x) :
    (b.paper.ey₂ s p x).Surjective ∧
      (b.paper.ey₂ s p x).ker.zone = z.red₂ p (b.paper.ev s x).ker.zone := by
  have w := b.wide hx
  have i := b.slim hx.width
  have k := b.af₂ i hp
  have a := b.ax i
  have f := b.sends_ey₂ hs hp hx.width
  have v := b.fy₂ hs hp
  refine ⟨f.surj k.frames v (b.syncU.ey₂_eq hs hp w),?_⟩
  have j : b.paper.Live s := hs
  rw [f.ker k.frames v (by rw [b.syncL.ey₂_eq hs hp w]; exact inf_le_right),
    (b.sends_ev hs hx.width).ker a.frames (b.fx (b.slim j.mu))
      (by rw [b.syncL.ev_eq hs w.width (by (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1
                                            let q2 := z.toSettings
                                            let q3 := Scale.v q2.sharp
                                            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                            let q7 := Tropic.Step.two q6
                                            let q8 := (paper b).toParams
                                            let q9 := Params.floorWide q8
                                            let q10 := Tropic.Step.one q6
                                            let q11 := Tropic.Op.sub q6 q9 q10
                                            let q12 := max (Slot.mu s - x) 0
                                            let q13 := Tropic.Step.zero q6
                                            let q14 := HB.ell (Slot.I s)
                                            let q15 := Tropic.Op.sub q6 q10 q14
                                            let q16 := Params.slotCap q8
                                            have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                            let q18 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q12 q13) fun h => q13) (Tropic.fork q6 2
                                                                               (fun h => q12) (Tropic.fork q6 3 (fun h => Slot.mu s - x) fun h => x))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => Slot.t s * Slot.ell s) (Tropic.fork q6 6
                                                                               (fun h => Tropic.Op.sub q6 q12 (Slot.mu s - x)) fun h => Tropic.Op.sub q6 q9 x)) (Tropic.fork q6 8 (fun h => q9) (Tropic.fork q6 9 (fun h => q15) fun h =>
                                                                               q14)))) (Tropic.fork q6 15 (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => q10) fun h => q11) (Tropic.fork q6 13 (fun h => Tropic.Op.sub q6 (Slot.t s) q16)
                                              (Tropic.fork q6 14 (fun h => q16) fun h => Slot.t s))) (Tropic.fork q6 18 (Tropic.fork q6 16 (fun h => Tropic.Step.cost q6 q16) (Tropic.fork q6 17 (fun h => Scale.v
                                              (Scale.of 2 Scale.instBot._proof_1)) fun h => 2)) (Tropic.fork q6 19 (fun h => Tropic.Op.sub q6 (Scale.v ⊥) 2) (Tropic.fork q6 20 (fun h => Scale.v ⊥) fun h => Tropic.Op.sub q6 (Scale.v ⊥)
                                              (Scale.v (Scale.of 2 Scale.instBot._proof_1)))))) }
                                            have q19 := Tropic.spot_intro q6 q18 3 (Slot.mu s - x) 23 rfl rfl
                                            have q20 := Tropic.spot_intro q6 q18 5 (Slot.t s * Slot.ell s) 23 rfl rfl
                                            have q21 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro q6 q18 4 x 23 rfl rfl) _ _ q20 (Tropic.Op.subRow q6 (Slot.t s * Slot.ell s) x)
                                            have q22 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q18 6 _ 23 rfl rfl) _ _ q19 _ _ (Tropic.spot_intro q6 q18 2 q12 23 rfl rfl) (Tropic.Op.subRow q6 q12 (Slot.mu s - x))
                                            have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ q22
                                            have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 q15 _ (@Tropic.spot_intro q6 q18 9 q15 23 rfl rfl) q14 _
                                              (@Tropic.spot_intro q6 q18 10 q14 23 rfl rfl) q10 _ (@Tropic.spot_intro q6 q18 11 q10 23 rfl rfl) (@Tropic.Op.subRow q6 q10 q14))) _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 q11 _
                                              (@Tropic.spot_intro q6 q18 12 q11 23 rfl rfl) q10 _ (@Tropic.spot_intro q6 q18 11 q10 23 rfl rfl) q9 _ (@Tropic.spot_intro q6 q18 8 q9 23 rfl rfl) (@Tropic.Op.subRow q6 q9 q10)))
                                            have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 7 _ 23 rfl rfl) x _ (Tropic.spot_intro q6 q18 4 x 23 rfl rfl) q9 _
                                              (@Tropic.spot_intro q6 q18 8 q9 23 rfl rfl) (@Tropic.Op.subRow q6 q9 x)) _ q24
                                            have q26 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
                                            have q29 := fun (q27 : ¬Tropic.Good q6 true false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q6 true true q14) (Tropic.Op.ltNot q6 q13 q14) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q27)
                                            have q30 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q6 q18 10 q14 23 rfl rfl) (Classical.byContradiction q29)
                                            have q32 := @Iff.mp _ (¬Tropic.Cmp q6 q16 q9 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q8)))
                                            have q33 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (Params.bigger z.toParams)) q2.bar q10) (@Iff.refl _) (@And.right _ _ (@Params.gaps_bigger _))
                                            have q34 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q10 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q33)
                                            have q35 := Tropic.spot_intro q6 q18 15 (Slot.t s) 23 rfl rfl
                                            have q38 := fun (q36 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q13 (Slot.t s)) (Slot.t_pos s)
                                              (Tropic.Step.of_zero q6 (Slot.t s) true q36)
                                            have q41 := fun (q39 : Tropic.Good q6 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q6 true true q14) (Tropic.Op.ltNot q6 q13 q14) (HB.ell_pos (Slot.I s))
                                              (Tropic.Step.of_zero q6 q14 true q39)
                                            have q42 := Tropic.Step.prod_nz q6 (Slot.t s) q14 (Slot.t s * Slot.ell s) rfl q38 q41
                                            have q43 := Tropic.Mag.ofMul _ _ _ _ q35 _ _ (Tropic.spot_intro q6 q18 10 q14 23 rfl rfl) _ _ q20 rfl q42
                                            have q44 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q18 16 _ 23 rfl rfl) (Tropic.Mag.rootMark q6 q16)
                                            have q45 := Tropic.Mag.ofUnit _ _ q16 _ q43
                                            have q46 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q8.u) q16 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q8)))
                                            have q47 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q18 14 q16 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 16 _ 23 rfl rfl) (Tropic.Step.cost_lb q6 q16) (Tropic.Step.cmp_z _ _ _ _ q46)
                                              (Tropic.Mag.twoMark q6 q16)
                                            have q48 := Tropic.spot_intro q6 q18 17 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 23 rfl rfl
                                            have q50 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q18 18 2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q18 11 q10 23 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
                                            have q51 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 q15 _ (@Tropic.spot_intro q6 q18 9 q15 23 rfl rfl) q14 _
                                              (Tropic.spot_intro q6 q18 10 q14 23 rfl rfl) q10 _ (Tropic.spot_intro q6 q18 11 q10 23 rfl rfl) (@Tropic.Op.subRow q6 q10 q14))) 2
                                            have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 19 _ 23 rfl rfl) _ _ (Tropic.spot_intro q6 q18 18 2 23 rfl rfl) _ _
                                              (@Tropic.spot_intro q6 q18 20 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 21 _ 23 rfl rfl) _ _ q48 _ _
                                              (@Tropic.spot_intro q6 q18 20 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ _))
                                            have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q50 _ q51) _ q52
                                            have q56 := fun (q54 : ¬Tropic.Good q6 true false q15) => @Iff.mp (q14 < 1) _ (Tropic.Op.ltNot q6 q14 q10) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q10 q14)
                                              (@Tropic.Step.sign_cover q6 q15 q54))
                                            have q57 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q6 q18 9 q15 23 rfl rfl) (Classical.byContradiction q56)
                                            have q58 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q57 2
                                            have q59 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q53) _ q58
                                            have q60 := Tropic.spot_intro q6 q18 19 (Tropic.Op.sub q6 (Scale.v ⊥) 2) 23 rfl rfl
                                            have q61 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) Scale.v_bot)
                                            have q62 := Tropic.spot_intro q6 q18 21 (Tropic.Op.sub q6 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 23 rfl rfl
                                            have q63 := Tropic.Op.eqSub q6 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
                                            have q64 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q63 rfl
                                            have q65 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ q62 (Tropic.Step.of_zero _ _ true q64)
                                            have q69 := fun (q49 : ¬Tropic.Promo q6 true q14 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17)))
                                              (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q48 q49) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))) q65 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 19))
                                              (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q60 q61) _ q66 :); (Tropic.Lin.finish q6 q18 true q14 true (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q6 q18 10 q14 23 rfl rfl) (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 18)) 1)
                                                                                                       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                       (Nat.pow 23 11))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19))
                                                                                                       (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))))))
                                                                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))))))
                                                                                                       (Tropic.Lin.plus _ _ _ _ _ q59 _ q67) 1 (@Tropic.checked q6 q18 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q13 q14) (HB.ell_pos
                                              (Slot.I s))) :)
                                            have q70 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q69)
                                            have q71 := Tropic.Mag.weak _ _ _ q7 _ _ q48 _ _ (Tropic.spot_intro q6 q18 11 q10 23 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q7 _ _ q70 q41)
                                              (Tropic.Mag.twoMark q6 q16)
                                            have q72 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q45 _ q44) _ (Tropic.Mag.plus _ _ _ _ q47 _ q71)
                                            have q73 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q18 10 q14 23 rfl rfl) _ _ q48 q70 q41 (Tropic.Mag.twoMark q6 q16)
                                            have q78 := fun (q75 : Tropic.Cmp q6 q7 q9 q14) => have q76 := (Tropic.Mag.plus _ _ _ _ q71 _ (@Tropic.Mag.plus q6 q18 q16 _ q73 _ (@Tropic.Mag.weak q6 q18 q16 q7 q9 _
                                              (Tropic.spot_intro q6 q18 8 q9 23 rfl rfl) q14 _ (Tropic.spot_intro q6 q18 10 q14 23 rfl rfl) q75 (@Tropic.Step.cmp_z q6 q16 q9 q10 q32) (Tropic.Mag.twoMark q6 q16))) :);
                                              have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 11 q10 23 rfl rfl) _ _ (Tropic.spot_intro q6 q18 8 q9 23 rfl rfl) q32 q34 _ q76 (@Tropic.checked q6 q18 _ 23 rfl rfl) :);
                                              (Tropic.Mag.finish _ _ q77 :)
                                            have q79 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q18 10 q14 23 rfl rfl) q78
                                            have q80 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q9 _ q24) (Tropic.Pack.spot (Nat.pow 23 10)) q79
                                            have q83 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 q15 _ (Tropic.spot_intro q6 q18 9 q15 23 rfl rfl) q14 _
                                              (Tropic.spot_intro q6 q18 10 q14 23 rfl rfl) q10 _ (Tropic.spot_intro q6 q18 11 q10 23 rfl rfl) (@Tropic.Op.subRow q6 q10 q14)))
                                            have q85 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q6 q18 10 q14 23 rfl rfl) (Classical.byContradiction q29)
                                            have q89 := fun (q87 : Tropic.Good q6 true true q15) => @Iff.mp (q14 < 1) _ (Tropic.Op.ltNot q6 q14 q10) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q10 q14) q87)
                                            have q91 := fun (q82 : ¬Tropic.Cmp q6 q7 q15 q10) => have q84 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 11 q10 23 rfl rfl) q82 :); have q86 := (Tropic.Lin.plus _ _ _ _
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q84 (Tropic.Pack.spot (Nat.pow 23 10)) q85 :);
                                              (Tropic.Lin.finish q6 q18 true q15 true (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q6 q18 9 q15 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 11))) (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Lin.plus _ _ _ _ _ q83 _ q86) 0 (@Tropic.checked q6 q18 _ 23 rfl rfl) q89 :)
                                            have q95 := fun (q92 : Tropic.Good q6 false false q15) => have q93 := (@Iff.mpr _ (Tropic.Good q6 true true q15) (Tropic.Op.leSub q6 q10 q14) (Tropic.Step.of_zero _ _ true q92) :);
                                              (@Iff.mp (q14 < 1) _ (Tropic.Op.ltNot q6 q14 q10) (Slot.ell_lt s) q93 :)
                                            have q96 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 9 q15 23 rfl rfl) _ _ (Tropic.spot_intro q6 q18 11 q10 23 rfl rfl) (Classical.byContradiction q91) q95 (Tropic.Mag.twoMark q6 q16)
                                            have q99 := fun (q81 : Tropic.Cmp q6 q7 q9 q15) => have q97 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 8 q9 23 rfl rfl) _ _ (Tropic.spot_intro q6 q18 9 q15 23 rfl rfl) q81
                                              (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.twoMark q6 q16) :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 11 q10 23 rfl rfl) _ _
                                              (Tropic.spot_intro q6 q18 8 q9 23 rfl rfl) q32 q34 _ (Tropic.Mag.plus _ _ _ _ q96 _ q97) (@Tropic.checked q6 q18 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q98 :)
                                            have q100 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q18 9 q15 23 rfl rfl) q99
                                            have q104 := fun (q74 : ¬Tropic.Cmp q6 q7 q9 q11) => have q101 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q18 12 q11 23 rfl rfl) q74 :);
                                              have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q100 (Tropic.Pack.spot (Nat.pow 23 12)) q101 :);
                                              (Tropic.Lin.finish q6 q18 false q9 false (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q6 q18 8 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.swap
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))) (Tropic.Pack.spot
                                                 (Nat.pow 23 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q102) 0 (@Tropic.checked q6 q18 _ 23 rfl rfl)
                                                 (Tropic.Step.cmp_z _ _ _ _ q32) :)
                                            have q105 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 8 q9 23 rfl rfl) _ _ (Tropic.spot_intro q6 q18 12 q11 23 rfl rfl) (Classical.byContradiction q104)
                                              (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.twoMark q6 q16)
                                            have q109 := fun (q106 : Tropic.Good q6 false false q11) => have q107 := (@Iff.mpr _ (Tropic.Good q6 true true q11) (Tropic.Op.leSub q6 q9 q10) (Tropic.Step.of_zero _ _ true q106) :);
                                              (@Iff.mp (1 < q9) _ (Tropic.Op.ltNot q6 q10 q9) (And.left (Params.gaps_floorWide q8)) q107 :)
                                            have q113 := Tropic.spot_intro q6 q18 13 (Tropic.Op.sub q6 (Slot.t s) q16) 23 rfl rfl
                                            have q114 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t s) q16)) (Tropic.Op.leSub q6 (Slot.t s) q16) (@And.right _ _ (@And.right _ _ j))
                                            have q115 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q113 q114
                                            have q119 := fun (q111 : ¬Tropic.Promo q6 true (Slot.t s) q16) => have q112 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 14 q16 23 rfl rfl) q111 :);
                                              have q116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q112 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q115 :);
                                              have q117 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ _ _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 13 _ 23 rfl rfl) q16 _
                                              (Tropic.spot_intro q6 q18 14 q16 23 rfl rfl) _ _ q35 (@Tropic.Op.subRow q6 _ q16))) _ q116 :);
                                              (Tropic.Lin.finish q6 q18 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 23 15)) q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot
                                                 (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 13))))) q117 0 (@Tropic.checked q6 q18 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q13 (Slot.t s)) (Slot.t_pos s)) :)
                                            have q120 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q119)
                                            have q121 := Tropic.Mag.weak _ _ _ q7 _ _ q35 _ _ (Tropic.spot_intro q6 q18 14 q16 23 rfl rfl) q120 q38 (Tropic.Mag.twoMark q6 q16)
                                            have q124 := fun (q31 : Tropic.Cmp q6 q7 q11 (Slot.t s * Slot.ell s)) => have q110 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 12 q11 23 rfl rfl) _ _ q20 q31 q109
                                              (Tropic.Mag.twoMark q6 q16) :); have q122 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q73 _ q105) _ (Tropic.Mag.plus _ _ _ _ q110 _ q121) :);
                                              have q123 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 11 q10 23 rfl rfl) _ _ (Tropic.spot_intro q6 q18 8 q9 23 rfl rfl) q32 q34 _ (Tropic.Mag.plus _ _ _ _ q72 _ q122)
                                              (@Tropic.checked q6 q18 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q123 :)
                                            have q125 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q20 q124)
                                            have q128 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 0 _ 23 rfl rfl) q13 _
                                              (@Tropic.spot_intro q6 q18 1 q13 23 rfl rfl) q12 _ (Tropic.spot_intro q6 q18 2 q12 23 rfl rfl) (@Tropic.Op.subRow q6 q12 q13)))
                                            have q129 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13)
                                            have q130 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q18 1 q13 23 rfl rfl) q129
                                            have q131 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q6 q18 0 _ 23 rfl rfl) (Tropic.Op.maxY q6 (Slot.mu s - x) q13)
                                            have q132 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 1)) q130 (Tropic.Pack.spot (Nat.pow 23 0)) q131
                                            have q134 := fun (q127 : ¬Tropic.Good q6 true false q12) => Tropic.Lin.finish q6 q18 true q12 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q6 q18 2 q12 23 rfl rfl) (Tropic.Pack.plus
                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q128 _ q132) 0 (@Tropic.checked q6 q18 _ 23 rfl rfl) q127
                                            have q136 := fun (q126 : Tropic.Promo q6 false q11 q12) => Tropic.Step.promo_sign _ _ _ _ q126 (Classical.byContradiction q134)
                                            have q137 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 2 q12 23 rfl rfl) q136
                                            have q140 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q6 q18 9 q15 23 rfl rfl) (Classical.byContradiction q56)
                                            have q141 := Tropic.spot_intro q6 q18 7 (Tropic.Op.sub q6 q9 x) 23 rfl rfl
                                            have q142 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q9 x)) (Tropic.Op.leSub q6 q9 x) (@And.right _ _ hx)
                                            have q143 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q141 q142) (Tropic.Pack.spot (Nat.pow 23 9)) q140
                                            have q147 := fun (q145 : Tropic.Good q6 true true q11) => @Iff.mp (1 < q9) _ (Tropic.Op.ltNot q6 q10 q9) (And.left (Params.gaps_floorWide q8)) (@Iff.mpr _ _ (Tropic.Op.leSub q6 q9 q10) q145)
                                            have q149 := fun (q4 : ¬Tropic.Cmp q6 q7 q11 (Tropic.Op.sub q6 q12 (Slot.mu s - x))) => have q138 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q6 q18 6 _ 23 rfl rfl) q4 :);
                                              have q139 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) q137 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q138 :); have q144 := (Tropic.Lin.plus _ _ _ _ _
                                              (Tropic.Lin.plus _ _ _ _ _ q26 _ q125) _ (Tropic.Lin.plus _ _ _ _ _ q139 _ q143) :);
                                              (Tropic.Lin.finish q6 q18 true q11 true (Tropic.Pack.spot (Nat.pow 23 12)) (@Tropic.spot_intro q6 _ 12 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))))
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))))))
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.spot (Nat.pow 23 9))))) q144 0
                                                 (@Tropic.checked q6 q18 _ 23 rfl rfl) q147 :)
                                            have q150 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q149) q109
                                            have q151 := Tropic.Step.of_zero _ (Tropic.Op.sub q6 q12 q13) true (Tropic.Op.maxComp q6 (Slot.mu s - x) q13 q150)
                                            have q152 := Tropic.spot_intro q6 q18 0 (Tropic.Op.sub q6 q12 q13) 23 rfl rfl
                                            have q153 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13)
                                            have q154 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q18 1 q13 23 rfl rfl) q153
                                            have q155 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q154 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q152 q151)
                                            have q156 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.radd q6 q18 _ _ q152 q13 _ (Tropic.spot_intro q6 q18 1 q13 23 rfl rfl) q12 _ (Tropic.spot_intro q6 q18 2 q12 23 rfl rfl)
                                              (@Tropic.Op.subRow q6 q12 q13))
                                            have q164 := fun (q1 : ¬AlmostLE q3 (Slot.mu s) x) => have q159 := (fun (q158 : ¬Tropic.Cmp q6 q3 q10 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q158) :); have q162 := (fun
                                              (q157 : Tropic.Good q6 true true q12) => have q160 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q134) q157 :); (Tropic.Step.cmp_link _ _ _ _
                                              (Classical.byContradiction q159) q34 q160 :) :); (Tropic.Lin.finish q6 q18 true q12 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro _ _ 2 _ 23 rfl rfl) (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 23 0))))) (Tropic.Lin.plus _ _ _ _ _ q156 _ q155) 0 (@Tropic.checked q6 q18 _ 23 rfl rfl) q162 :)
                                            exact Classical.byContradiction q164))]; exact inf_le_right)]
  refine (k.down_zone _).trans (Eq.symm ?_)
  refine (congrArg (z.red₂ p) (a.down_zone _)).trans ?_
  have h {U} (u : Sync z U) :
      z.red₂ p ((z.restrict U x).zone ⊓ (z.ev s x).ker.zone) =
        (z.bind₂ U p x).zone ⊓ (z.ey₂ s p x).ker.zone := by
    rw [← Sub.zone_inf,← Sub.zone_inf,(u.kernel_eye hs hp w).1,z.zone_onDouble]
  exact red_hem z.Q.toQBar hp a.lo k.lo rfl (h b.syncL) (h b.syncU)

instance spout : TrayPage b.paper where
  free_Y₂_mass hs hp := b.double_free hs hp
  ey₂_wide hs hp hx := b.scope hs hp hx
  roll_le_tray hs hp _ m := (b.wraps hs hp _ m).swells
  pour_surj hs hp _ m := (b.wraps hs hp _ m).onto
  pour_ker hs hp _ m := (b.wraps hs hp _ m).ker
  tray_unwind hs hp hq := b.loose hs hp hq
  tray_dim_mass hs hp hq hm := b.basin_dim hs hp hq hm
  pour_sub hs hp hq hm hn j := b.spills hs hp hq hm hn j
  ey₂_vy₂ hs hp j := ((b.sends_ey₂ hs hp j.right).comp (b.sends_vy₂ hp j)).eq
    ((b.sends_ver₂ hs hp j.ok).comp (b.sends_ey₂ hs hp j.left)) (z.ey₂_vy₂ hs hp (b.pass j))
  res₂_ey₂ hs ht hp hx := ((b.sends_res₂ hs hp ht).comp (b.sends_ey₂ hs hp hx)).eq
    (b.sends_ey₂ (hs.mono ht) hp hx) (z.res₂_ey₂ hs ht hp (b.width hx))
  pour_res hs ht hp hq hm := (b.port hs hp hq hm).mount (b.port (hs.mono ht) hp hq hm)
    (b.sends_res₂ hs hp ht) (b.sends_resY hs hp ht hm)
    (z.pour_res hs ht hp (b.seat hq) (b.valid hm))
  pour_ver hs hp hq hm hn a f := (b.port hs hp hq hm).mount (b.port hs hp hq hn)
    (b.sends_ver₂ hs hp a) (b.sends_fly hs hp hm hn f)
    (z.pour_ver hs hp (b.seat hq) (b.valid hm) (b.valid hn) a f)
  pour_ey hs hp hq hx := (b.slice (b.slim hx) hp).2.mount
    (b.port hs hp hq b.paper.valid_canon)
    ((b.sends_ver₂ hs hp (z.ok_powMat ..)).comp (b.sends_ey₂ hs hp hx))
    (b.sends_ey hs hp hx)
    (z.pour_ey hs hp (b.seat hq) (b.width hx))
  pour_more {s p q r m} hs hp hq hr hm h := by
    have a : z.OK (z.powMat z.q ((r:ℤˢ)-q)) := by
      rw [show (r:ℤˢ)-q = ((r-q:ℕˢ):ℤˢ) by revert h; (suffices qqq0 : ∀ {q r : ℕ}, q ≤ r → HSub.hSub (α := ℤ) (Nat.cast r) (Nat.cast q) = Nat.cast (r - q) from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         have qq9 := @instSubHy._proof_1 ℤ Int.instSub (hnatCast r) (hnatCast q)
                                                         have qq27 := fun (qq1 : ShelfModel.Stage) => have qq25 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 q qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                           (fixed ℕ) _ q _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q) _ qq6 :); have qq23 := (fun
                                                           (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 r qq4) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ r _ qq4 qq6 qq5 :); have qq8 := (Transfer.Prog.tr_readProp _
                                                           (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq7 :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ r _ qq4 (@Transfer.Prog.models_empty qq1) qq5 :);
                                                           have qq11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt r) _ qq10 :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast r) _
                                                           (fun i => Nat.cast (qq4 i)) (@Transfer.Prog.models_empty qq1) qq11 :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast q) _ (fun i => Nat.cast
                                                           (qq2 i)) qq12 qq13 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q _ qq2 qq10 qq3 :); have qq16 := (Transfer.Prog.rep_read _ _ _ _ _
                                                           (@instSubHy._proof_1 ℕ instSubNat r q) _ qq15 :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (r - q) _ (fun i => qq4 i - qq2 i)
                                                           (@Transfer.Prog.models_empty qq1) qq16 :); have qq18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (r - q)) _ qq17 :); have qq19 := (Transfer.tr_eq _ _ _
                                                           (hnatCast (r - q)) _ _ (Transfer.Prog.rep_read _ _ _ _ _ qq9 _ qq14) qq18 :); have qq21 := (fun (qq20 : ShelfModel.Sample) => @qqq0 (qq2 qq20) (qq4 qq20) :);
                                                           have qq22 := (Transfer.finish _ _ (Transfer.tr_arrow _ _ _ _ qq8 qq19) qq21 :); (Transfer.doneBase qq1 _ qq22 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                           (@Transfer.tr_std qq1 Type ℕ) qq23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq25 :)
                                                         exact Transfer.doneClose _ _ qq27); clear q r hq hr; intro q r); omega]
      exact z.ok_powMat ..
    exact (b.port hs hp hq hm).mount (b.port hs hp hr hm)
      (b.sends_ver₂ hs hp a) (Sends.id (b.fy hs hp m).toPartial)
      (z.pour_more hs hp (b.seat hq) (b.seat hr) (b.valid hm) h)

end Span

end OAI.NumberTheory.RankCircuits.Square
