-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Rebase.Sight
public import OAI.NumberTheory.EllipticRank.Rebase.Reed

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

set_option linter.unusedSectionVars false

theorem fx_mu {s} (hs : z.Live s) :
    Frames (b.rx s.mu) (z.restrict b.L s.mu) (z.restrict b.U s.mu) :=
  b.fx (by (set_option backward.isDefEq.respectTransparency false in
            let q2 := z.toParams
            have q3 := And.left (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
            let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
            let q6 := Scale.v (Params.basic q2)
            let q7 := Params.ledge q2
            let q8 := Tropic.Step.one q5
            have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q7 q8) (@Iff.refl _) q3
            let q10 := Tropic.Step.two q5
            let q11 := q2.toSettings
            have q12 := @Iff.mp _ (¬Tropic.Cmp q5 q10 (Scale.v q11.G) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
            have q13 := Tropic.Step.cmp_link q5 (Scale.v q11.sharp) (Scale.v q11.G) q8 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q12)
            let q15 := Tropic.Step.zero q5
            have q17 := fun (q14 : Tropic.Good q5 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) (Tropic.Op.ltNot q5 q15 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q5 (Slot.t s) true q14)
            let q19 := HB.ell (Slot.I s)
            have q21 := fun (q18 : Tropic.Good q5 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q5 true true q19) (Tropic.Op.ltNot q5 q15 q19) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q5 q19 true q18)
            let q22 := Slot.t s * Slot.ell s
            have q23 := Tropic.Step.prod_nz q5 (Slot.t s) q19 q22 rfl q17 q21
            let q24 := Params.slotCap q2
            let q25 := Tropic.Op.sub q5 q7 q8
            let q26 := Params.floorWide q2
            let q27 := Tropic.Op.sub q5 q8 q19
            have q28 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
            let q29 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q7) (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => q19)
                                               fun h => q22))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q24) fun h => q24) (Tropic.fork q5 7 (fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1)) (Tropic.fork q5 8
                                               (fun h => q25) fun h => q26)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q26) fun h => q6) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 q6)
              (Tropic.fork q5 13 (fun h => q27) fun h => 2))) (Tropic.fork q5 16 (Tropic.fork q5 15 (fun h => Tropic.Op.sub q5 (Scale.v ⊥) 2) fun h => Scale.v ⊥) (Tropic.fork q5 17 (fun h => Tropic.Op.sub q5 (Scale.v ⊥) (Scale.v
              (Scale.of 2 Scale.instBot._proof_1))) (Tropic.fork q5 18 (fun h => Tropic.Op.sub q5 q22 q7) fun h => Tropic.Op.sub q5 (Slot.t s) q24)))) }
            have q30 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q29 2 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q5 q29 3 q19 23 rfl rfl) _ _ (Tropic.spot_intro q5 q29 4 q22 23 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q22) q23
            have q31 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Tropic.Mag.join q5 q6 q24) q26) _ q30
            have q32 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q29 5 _ 23 rfl rfl) (@Tropic.Mag.rightMark q5 _ q6 q24 (@Tropic.Mag.leftMark q5 _ _ q26 (@Tropic.Mag.rootMark q5 _)))
            let q33 := Scale.v q11.u
            have q34 := @Iff.mp _ (¬Tropic.Cmp q5 q33 q24 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
            have q35 := Tropic.spot_intro q5 q29 5 (Tropic.Step.cost q5 q24) 23 rfl rfl
            have q36 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q6 q24) q26)
            have q37 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q5 q29 6 q24 23 rfl rfl) _ _ q35 (Tropic.Step.cost_lb q5 q24) (Tropic.Step.cmp_z _ _ _ _ q34) q36
            have q38 := Tropic.spot_intro q5 q29 7 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 23 rfl rfl
            have q40 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q5 q29 _ (@Tropic.Lin.radd q5 q29 q27 _ (@Tropic.spot_intro q5 q29 13 q27 23 rfl rfl) q19 _ (Tropic.spot_intro q5 q29 3 q19 23 rfl rfl) q8 _
              (Tropic.spot_intro q5 q29 0 q8 23 rfl rfl) (@Tropic.Op.subRow q5 q8 q19))) 2
            have q41 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q29 14 2 23 rfl rfl) _ _ (Tropic.spot_intro q5 q29 0 q8 23 rfl rfl) _ _ (Tropic.Op.castRow q5 2)
            have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q29 _ (@Tropic.Lin.radd q5 q29 _ _ (@Tropic.spot_intro q5 q29 15 _ 23 rfl rfl) _ _ (Tropic.spot_intro q5 q29 14 2 23 rfl rfl) _ _
              (@Tropic.spot_intro q5 q29 16 _ 23 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.radd q5 q29 _ _ (@Tropic.spot_intro q5 q29 17 _ 23 rfl rfl) _ _ q38 _ _ (@Tropic.spot_intro q5 q29 16 _ 23 rfl rfl)
              (@Tropic.Op.subRow q5 _ _))
            have q43 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q40 _ q41) _ q42
            have q46 := fun (q44 : ¬Tropic.Good q5 true false q27) => @Iff.mp (q19 < 1) _ (Tropic.Op.ltNot q5 q19 q8) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q8 q19) (@Tropic.Step.sign_cover q5 q27 q44))
            have q47 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q5 q29 13 q27 23 rfl rfl) (Classical.byContradiction q46)
            have q48 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 13)) q47 2
            have q49 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q43) _ q48
            have q50 := Tropic.spot_intro q5 q29 15 (Tropic.Op.sub q5 (Scale.v ⊥) 2) 23 rfl rfl
            have q51 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ _) Scale.v_bot)
            have q52 := Tropic.spot_intro q5 q29 17 (Tropic.Op.sub q5 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 23 rfl rfl
            have q53 := Tropic.Op.eqSub q5 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
            have q54 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q53 rfl
            have q55 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ q52 (Tropic.Step.of_zero _ _ true q54)
            have q59 := fun (q39 : ¬Tropic.Promo q5 true q19 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))
              (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q38 q39) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 15))
              (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q50 q51) _ q56 :); (Tropic.Lin.finish q5 q29 true q19 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q5 q29 3 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 3)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                       (Tropic.Pack.spot (Nat.pow 23 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot
                                                                       (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.Pack.spot
                                                                       (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 13)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 23 15)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))))))
                                                                       (Tropic.Lin.plus _ _ _ _ _ q49 _ q57) 1 (@Tropic.checked q5 q29 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q15 q19) (HB.ell_pos (Slot.I s))) :)
            have q60 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59)
            have q61 := Tropic.Mag.weak _ _ _ q10 _ _ q38 _ _ (Tropic.spot_intro q5 q29 0 q8 23 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q10 _ _ q60 q21) q36
            have q62 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q31 _ q32) _ (Tropic.Mag.plus _ _ _ _ q37 _ q61)
            have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q29 _ (@Tropic.Lin.radd q5 q29 q27 _ (Tropic.spot_intro q5 q29 13 q27 23 rfl rfl) q19 _ (Tropic.spot_intro q5 q29 3 q19 23 rfl rfl) q8 _
              (Tropic.spot_intro q5 q29 0 q8 23 rfl rfl) (@Tropic.Op.subRow q5 q8 q19))) _ (@Tropic.Lin.rzNeg q5 q29 _ (@Tropic.Lin.radd q5 q29 q25 _ (Tropic.spot_intro q5 q29 8 q25 23 rfl rfl) q8 _
              (Tropic.spot_intro q5 q29 0 q8 23 rfl rfl) q7 _ (Tropic.spot_intro q5 q29 1 q7 23 rfl rfl) (@Tropic.Op.subRow q5 q7 q8)))
            have q66 := Tropic.Mag.weak _ _ _ q10 _ _ q38 _ _ (Tropic.spot_intro q5 q29 0 q8 23 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q10 _ _ q60 q21) (Tropic.Mag.twoMark q5 q6)
            have q69 := fun (q65 : Tropic.Cmp q5 q10 q7 q19) => have q67 := (Tropic.Mag.plus _ _ _ _ q66 _ (@Tropic.Mag.plus q5 q29 q6 _ (@Tropic.Mag.weak q5 q29 q6 q10 q19 _ (Tropic.spot_intro q5 q29 3 q19 23 rfl rfl) _ _ q38 q60 q21
              (Tropic.Mag.twoMark q5 q6)) _ (@Tropic.Mag.weak q5 q29 q6 q10 q7 _ (Tropic.spot_intro q5 q29 1 q7 23 rfl rfl) q19 _ (Tropic.spot_intro q5 q29 3 q19 23 rfl rfl) q65 (@Tropic.Step.cmp_z q5 q6 q7 q8 q9)
              (Tropic.Mag.twoMark q5 q6))) :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q29 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q5 q29 1 q7 23 rfl rfl) q9 q13 _ q67 (@Tropic.checked q5 q29 _ 23 rfl rfl) :);
              (Tropic.Mag.finish _ _ q68 :)
            have q70 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q29 3 q19 23 rfl rfl) q69
            have q71 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q64) (Tropic.Pack.spot (Nat.pow 23 3)) q70
            have q74 := Tropic.Lin.ofZero _ _ true q27 _ (@Tropic.Lin.rzNeg q5 q29 _ (@Tropic.Lin.radd q5 q29 q27 _ (Tropic.spot_intro q5 q29 13 q27 23 rfl rfl) q19 _ (Tropic.spot_intro q5 q29 3 q19 23 rfl rfl) q8 _
              (Tropic.spot_intro q5 q29 0 q8 23 rfl rfl) (@Tropic.Op.subRow q5 q8 q19)))
            have q78 := fun (q76 : ¬Tropic.Good q5 true false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q5 true true q19) (Tropic.Op.ltNot q5 q15 q19) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q76)
            have q79 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q5 q29 3 q19 23 rfl rfl) (Classical.byContradiction q78)
            have q83 := fun (q81 : Tropic.Good q5 true true q27) => @Iff.mp (q19 < 1) _ (Tropic.Op.ltNot q5 q19 q8) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q8 q19) q81)
            have q85 := fun (q73 : ¬Tropic.Cmp q5 q10 q27 q8) => have q75 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q29 0 q8 23 rfl rfl) q73 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 23 0))) q75 (Tropic.Pack.spot (Nat.pow 23 3)) q79 :); (Tropic.Lin.finish q5 q29 true q27 true (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.spot_intro q5 q29 13 q27 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))))
                                                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Lin.plus _ _ _ _ _ q74 _ q80) 0
                                                                                (@Tropic.checked q5 q29 _ 23 rfl rfl) q83 :)
            have q89 := fun (q86 : Tropic.Good q5 false false q27) => have q87 := (@Iff.mpr _ (Tropic.Good q5 true true q27) (Tropic.Op.leSub q5 q8 q19) (Tropic.Step.of_zero _ _ true q86) :);
              (@Iff.mp (q19 < 1) _ (Tropic.Op.ltNot q5 q19 q8) (Slot.ell_lt s) q87 :)
            have q90 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q29 13 q27 23 rfl rfl) _ _ (Tropic.spot_intro q5 q29 0 q8 23 rfl rfl) (Classical.byContradiction q85) q89 (Tropic.Mag.twoMark q5 q6)
            have q93 := fun (q72 : Tropic.Cmp q5 q10 q7 q27) => have q91 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q29 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q5 q29 13 q27 23 rfl rfl) q72 (Tropic.Step.cmp_z _ _ _ _ q9)
              (Tropic.Mag.twoMark q5 q6) :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q29 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q5 q29 1 q7 23 rfl rfl) q9 q13 _ (Tropic.Mag.plus _ _ _ _ q90 _ q91)
              (@Tropic.checked q5 q29 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q92 :)
            have q94 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q29 13 q27 23 rfl rfl) q93
            have q98 := fun (q63 : ¬Tropic.Cmp q5 q10 q7 q25) => have q95 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q29 8 q25 23 rfl rfl) q63 :); have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
              (Nat.pow 23 13)) q94 (Tropic.Pack.spot (Nat.pow 23 8)) q95 :); (Tropic.Lin.finish q5 q29 false q7 false (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q5 q29 1 q7 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap
                                                                                (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 0)))
                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13))
                                                                                (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Lin.plus _ _ _ _ _ q71 _ q96) 0 (@Tropic.checked q5 q29 _ 23 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q9) :)
            have q99 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q29 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q5 q29 8 q25 23 rfl rfl) (Classical.byContradiction q98) (Tropic.Step.cmp_z _ _ _ _ q9) q36
            have q100 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q29 _ q10 q19 _ (Tropic.spot_intro q5 q29 3 q19 23 rfl rfl) _ _ q38 q60 q21 q36) _ q99
            have q102 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q29 _ (@Tropic.Lin.radd q5 q29 _ _ (@Tropic.spot_intro q5 q29 18 _ 23 rfl rfl) q7 _ (Tropic.spot_intro q5 q29 1 q7 23 rfl rfl) q22 _
              (Tropic.spot_intro q5 q29 4 q22 23 rfl rfl) (@Tropic.Op.subRow q5 q22 q7))) _ q64
            have q103 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q5 q29 3 q19 23 rfl rfl) (Classical.byContradiction q78)
            have q104 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q102) (Tropic.Pack.spot (Nat.pow 23 3)) q103
            have q109 := fun (q107 : ¬Tropic.Good q5 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) (Tropic.Op.ltNot q5 q15 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q107)
            have q110 := Tropic.Step.prod_sign q5 (Slot.t s) q19 q22 rfl false false (Classical.byContradiction q109) (Classical.byContradiction q78)
            have q114 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q5 q29 13 q27 23 rfl rfl) (Classical.byContradiction q46)
            have q119 := fun (q117 : Tropic.Good q5 true true q25) => @Iff.mp (1 < q7) _ (Tropic.Op.ltNot q5 q8 q7) (@And.left _ _ (@Params.ledge_gaps q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q7 q8) q117)
            have q125 := fun (q122 : Tropic.Good q5 false false q25) => have q123 := (@Iff.mpr _ (Tropic.Good q5 true true q25) (Tropic.Op.leSub q5 q7 q8) (Tropic.Step.of_zero _ _ true q122) :);
              (@Iff.mp (1 < q7) _ (Tropic.Op.ltNot q5 q8 q7) (And.left (Params.ledge_gaps q2)) q123 :)
            have q129 := Tropic.spot_intro q5 q29 19 (Tropic.Op.sub q5 (Slot.t s) q24) 23 rfl rfl
            have q130 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Slot.t s) q24)) (Tropic.Op.leSub q5 (Slot.t s) q24) (@And.right _ _ (@And.right _ _ hs))
            have q131 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q129 q130
            have q135 := fun (q127 : ¬Tropic.Promo q5 true (Slot.t s) q24) => have q128 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q29 6 q24 23 rfl rfl) q127 :); have q132 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 23 6))) q128 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))) q131 :); have q133 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q29 _ _ _ (@Tropic.Lin.radd q5 q29 _ _
              (@Tropic.spot_intro q5 q29 19 _ 23 rfl rfl) q24 _ (Tropic.spot_intro q5 q29 6 q24 23 rfl rfl) _ _ (Tropic.spot_intro q5 q29 2 (Slot.t s) 23 rfl rfl) (@Tropic.Op.subRow q5 _ q24))) _ q132 :);
              (Tropic.Lin.finish q5 q29 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q5 q29 2 (Slot.t s) 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19))
                 (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))))) q133 0
                 (@Tropic.checked q5 q29 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q15 (Slot.t s)) (Slot.t_pos s)) :)
            have q136 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q135)
            have q137 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q5 q29 2 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q5 q29 6 q24 23 rfl rfl) q136 q17 q36
            have q140 := @Iff.mp _ (¬Tropic.Cmp q5 q24 q26 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
            have q141 := @Iff.mp _ (¬Tropic.Cmp q5 q33 q26 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
            have q142 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q5 q29 9 q26 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q29 10 _ 23 rfl rfl) (Tropic.Step.cost_lb q5 q26) (Tropic.Step.cmp_z _ _ _ _ q141) q36
            have q143 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q29 _ q26 _ (@Tropic.spot_intro q5 q29 10 _ 23 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q26 (@Tropic.Mag.rootMark q5 _))) _ q142
            have q144 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q29 _ _ (@Tropic.Mag.ofOne q5 q29 _ (Tropic.spot_intro q5 q29 0 q8 23 rfl rfl))) _ q143
            have q145 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q29 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q5 q29 9 q26 23 rfl rfl) q140 q13 _ q144 (@Tropic.checked q5 q29 _ 23 rfl rfl)
            have q146 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q29 12 _ 23 rfl rfl) (@Tropic.Mag.leftMark q5 _ q6 q24 (@Tropic.Mag.leftMark q5 _ _ q26 (@Tropic.Mag.rootMark q5 _)))
            have q147 := @Iff.mp _ (¬Tropic.Cmp q5 q33 q6 q8) (@Iff.refl _) (@And.left _ _ (@Params.gaps_basic q2))
            have q148 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q5 q29 11 q6 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q29 12 _ 23 rfl rfl) (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q147) q36
            have q149 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q29 _ _ (@Tropic.Mag.ofOne q5 q29 _ (Tropic.spot_intro q5 q29 0 q8 23 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q146 _ q148)
            have q150 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q29 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q5 q29 11 q6 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _
              (Params.ledge_gaps q2)))) q13 _ q149 (@Tropic.checked q5 q29 _ 23 rfl rfl)
            have q152 := fun (q1 : ¬Params.Slim q2 (Slot.mu s)) => have q112 := (fun (q106 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q22 q7)) => have q111 := (@Iff.mpr (Slot.mu s ≤ q7) (Tropic.Good q5 true true
              (Tropic.Op.sub q5 q22 q7)) (Tropic.Op.leSub q5 q22 q7) (@Tropic.Step.sign_cover q5 _ q106) :); (q1 (@And.intro (0 ≤ Slot.mu s) _ q110 q111) :) :); have q113 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _
              (@Tropic.spot_intro q5 q29 18 _ 23 rfl rfl) (Classical.byContradiction q112) :); have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 18)) q113 (Tropic.Pack.spot (Nat.pow 23 13)) q114 :); have q121 := (fun
              (q101 : ¬Tropic.Cmp q5 q10 q25 q22) => have q105 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q29 4 q22 23 rfl rfl) q101 :); have q116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 23 4))) q105 _ q115 :); (Tropic.Lin.finish q5 q29 true q25 true (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q5 q29 8 q25 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
              (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))))) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))
              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Lin.plus _ _ _ _ _ q104 _ q116) 0 (@Tropic.checked q5 q29 _ 23 rfl rfl) q119 :) :); have q126 := (Tropic.Mag.weak _ _ _ _ _ _
              (Tropic.spot_intro q5 q29 8 q25 23 rfl rfl) _ _ (Tropic.spot_intro q5 q29 4 q22 23 rfl rfl) (Classical.byContradiction q121) q125 q36 :); have q138 := (Tropic.Mag.plus _ _ _ _ q100 _ (Tropic.Mag.plus _ _ _ _ q126 _ q137) :);
              have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) q9 q13 _ (Tropic.Mag.plus _ _ _ _ q62 _ q138) (@Tropic.checked q5 q29 _ 23 rfl rfl) :);
              have q151 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q139 q145) q150 :); (Tropic.Mag.finish _ _ q151 :)
            exact Classical.byContradiction q152))

def etch_vx (x y A) :=
  etch (b.rx x) (b.rx y) (z.vx x y A)
    (z.Hatch x y A) (by
      intro hj
      exact Preserves.between
        (b.fx hj.1) (b.fx hj.2.1)
        (b.syncL.vx (z.hatch_pass hj))
        (b.syncU.vx (z.hatch_pass hj)))

theorem legal_etch_vx : Legal b.etch_vx := by unfold etch_vx; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 =>
                                                (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_etch J_2) (Plot.app (Sheets.legal_V z.toSheets J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app
                                                   (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :) (Plot.app (Sheets.legal_V z.toSheets J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
                                                   (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Sheets.legal_V (sheets b) J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                   (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :) (Plot.app (Sheets.legal_V (sheets b) J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                   (plot_id J_2) :) :) :) :) (Plot.app (legal_rx b J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :)
                                                   (Plot.app (legal_rx b J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plates.legal_vx z J_2) (Plot.app
                                                   (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
                                                   (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) a_2 :) :) (Plot.app (Plot.app (Plot.app (Params.legal_hatch z.toParams J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app
                                                   (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                   (plot_id J_2) :) :) :) a_2 :) :) (plot_proof fun i hj => Preserves.between (fx b hj.left) (fx b hj.right.left) (Sync.vx b.syncL (Plates.hatch_pass z hj)) (Sync.vx b.syncU
  (Plates.hatch_pass z hj))) :)

def etch_vy (p x y A) :=
  etch (b.rf x p) (b.rf y p) (z.vy p x y A)
    (z.Has p ∧ z.Hatch x y A) (by
      rintro ⟨hp, hj⟩
      exact Preserves.between
        (b.ff hj.1 hp) (b.ff hj.2.1 hp)
        (b.syncL.vy hp (z.hatch_pass hj))
        (b.syncU.vy hp (z.hatch_pass hj)))

theorem legal_etch_vy : Legal b.etch_vy := by unfold etch_vy; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 =>
                                                         (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_etch J_3) (Plot.app (Plot.app (Sheets.legal_Vy z.toSheets J_3) (Plot.app
                                                           (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) (Plot.app (Plot.asLegal a J_3) (Plot.app
                                                           (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) :) (Plot.app (Plot.app
                                                           (Sheets.legal_Vy z.toSheets J_3) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) (Plot.app (Plot.asLegal a J_3) (Plot.app
                                                           (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) :) (Plot.app (Plot.app (Sheets.legal_Vy
                                                           (sheets b) J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) (Plot.app (Plot.asLegal a J_3)
                                                           (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) :) (Plot.app (Plot.app (Sheets.legal_Vy
                                                           (sheets b) J_3) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3)
                                                           (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) :) (Plot.app (Plot.app (legal_rf b J_3) (Plot.app (Plot.asLegal a_1 J_3)
                                                           (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                           (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) :) (Plot.app (Plot.app (legal_rf b J_3) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app
                                                           (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                           (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_vy z J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app
                                                           (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app
                                                           (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                           (plot_id J_3) :) :) :) a_3 :) :) (Plot.app (Plot.app (legal_and J_3) (Transfer.Prog.plot_readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × ρ.1.2) (fun ρ => ρ.2 ∈ ρ.1.2)
                                                           (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2)
                                                           (HFinset hPrimes)
                                                            (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                               (GermKit.U.standard Type) Transfer.Prog.empty hPrimes) z.primes) J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :))) :) (Plot.app (Plot.app (Plot.app (Params.legal_hatch z.toParams J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) a_3 :) :) :) (plot_proof fun i a => And.casesOn a fun hp hj => Preserves.between (ff b hj.left hp) (ff b hj.right.left hp) (Sync.vy b.syncL hp (Plates.hatch_pass z hj)) (Sync.vy b.syncU hp (Plates.hatch_pass z hj))) :)

def etch_vy₂ (p x y A) :=
  etch (b.rf₂ x p) (b.rf₂ y p) (z.vy₂ p x y A)
    (z.Has p ∧ z.Hatch x y A) (by
      rintro ⟨hp, hj⟩
      exact Preserves.between
        (b.ff₂ hj.1 hp) (b.ff₂ hj.2.1 hp)
        (b.syncL.vy₂ hp (z.hatch_pass hj))
        (b.syncU.vy₂ hp (z.hatch_pass hj)))

theorem legal_etch_vy₂ : Legal b.etch_vy₂ := by unfold etch_vy₂; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 =>
                                                           (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_etch J_3) (Plot.app (Plot.app (Sheets.legal_V₂ z.toSheets J_3) (Plot.app
                                                             (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) (Plot.app (Plot.asLegal a J_3) (Plot.app
                                                             (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) :) (Plot.app (Plot.app
                                                             (Sheets.legal_V₂ z.toSheets J_3) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) (Plot.app (Plot.asLegal a J_3) (Plot.app
                                                             (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) :) (Plot.app (Plot.app (Sheets.legal_V₂
                                                             (sheets b) J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) (Plot.app
                                                             (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) :) (Plot.app
                                                             (Plot.app (Sheets.legal_V₂ (sheets b) J_3) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) (Plot.app (Plot.asLegal a J_3) (Plot.app
                                                             (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) :) (Plot.app (Plot.app (legal_rf₂ b J_3)
                                                             (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) (Plot.app (Plot.asLegal a J_3) (Plot.app
                                                             (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) :) (Plot.app (Plot.app (legal_rf₂ b J_3)
                                                             (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                             (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_vy₂ z J_3) (Plot.app
                                                             (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) (Plot.app
                                                             (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app
                                                             (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) a_3 :) :) (Plot.app (Plot.app (legal_and J_3) (Transfer.Prog.plot_readProp
                                                             ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × ρ.1.2) (fun ρ => ρ.2 ∈ ρ.1.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) (legal_auto
                                                             (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset hPrimes)
                                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                 (GermKit.U.standard Type) Transfer.Prog.empty hPrimes) z.primes) J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :))) :) (Plot.app (Plot.app (Plot.app (Params.legal_hatch z.toParams J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) a_3 :) :) :) (plot_proof fun i a => And.casesOn a fun hp hj => Preserves.between (ff₂ b hj.left hp) (ff₂ b hj.right.left hp) (Sync.vy₂ b.syncL hp (Plates.hatch_pass z hj)) (Sync.vy₂ b.syncU hp (Plates.hatch_pass z hj))) :)

def etch_ev (s x) :=
  etch (b.rx x) (b.rx s.mu) (z.ev s x)
    (z.Live s ∧ z.Slim x) (by
      rintro ⟨hs, hx⟩
      exact Preserves.between
        (b.fx hx) (b.fx_mu hs)
        (b.syncL.ev hs (z.slim_width hx))
        (b.syncU.ev hs (z.slim_width hx)))

theorem legal_etch_ev : Legal b.etch_ev := by unfold etch_ev; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_etch J_1)
  (Plot.app (Sheets.legal_V z.toSheets J_1) a_1 :) :) (Plot.app (Sheets.legal_X z.toSheets J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :) :) :) (Plot.app (Sheets.legal_V (sheets b) J_1) a_1 :) :)
  (Plot.app (Sheets.legal_V (sheets b) J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
  (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
  (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :))))))) :) :) (Plot.app (legal_rx b J_1) a_1 :) :) (Plot.app (legal_rx b J_1) (Transfer.Prog.plot_read
  ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read
  ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :))))
  (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ =>
  Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :))))))) :) :) (Plot.app (Plot.app
  (Plates.legal_ev z J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :) :) a_1 :) :) (Plot.app (Plot.app (legal_and J_1) (Plot.app (Plot.app (legal_and J_1) (Transfer.Prog.plot_readProp
  ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read
  ((_ : PUnit.{1}) × Band) (fun ρ => ℝ)
                                                                                                                                               (fun ρ => ρ.2.b) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band)
                                                                                                                                                 (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp)
                                                                                                                                                 (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
                                                                                                                                                 (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
                                                                                                                                                 (legal_ieval_const r J_1) (plot_id J_1) :) :)))))) (legal_auto (Params.slotCap z.toParams) J_1))) :) (Plot.app (Plot.app (legal_and J_1) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2⁻¹) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.a) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :)))))))) (legal_auto (Params.slotCap z.toParams) J_1))) :) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :)))) (legal_auto (Params.slotCap z.toParams) J_1))) :) :) :) (Plot.app (Params.legal_slim z.toParams J_1) a_1 :) :) :) (plot_proof fun i a => And.casesOn a fun hs hx => Preserves.between (fx b hx) (fx_mu b hs) (b.syncL.ev hs (Plates.slim_width z hx)) (b.syncU.ev hs (Plates.slim_width z hx))) :)

def etch_br (s A) :=
  etch (b.rx s.mu) (b.rx s.mu) (z.br s A)
    (z.Live s ∧ z.ListB A) (by
      rintro ⟨hs, hd⟩
      exact Preserves.between
        (b.fx_mu hs) (b.fx_mu hs)
        (b.syncL.br hs (z.listed hd))
        (b.syncU.br hs (z.listed hd)))

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem legal_etch_br : Legal b.etch_br := by unfold etch_br; (set_option backward.isDefEq.respectTransparency false in
                                                                        rename_i qi1
                                                                        let q9 := z.toParams
                                                                        let q10 := Params.branch q9
                                                                        let q12 := q9.toSettings
                                                                        let q52 := q9.k
                                                                        let q53 := q12.L
                                                                        let q54 := NF.Gal q52
                                                                        let q55 : (Hy ℝ) := hnatCast q12.n
                                                                        let q60 := fun (ρ : PUnit.{1}) => StationField
                                                                        have q61 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : (_ : Sigma q60) × Type) × Type) × Type)))
                                                                        have q95 := fun (q85 : Slot) (q86 : NSA.Obj.El q10) (q87 : Params.Live q9 q85 ∧ Params.ListB q9 q86) => have q93 := (fun (q88 : Params.Live q9 q85)
                                                                          (q89 : Params.ListB q9 q86) => have q90 := (Sync.br (@syncL z b) q88 (@Plates.listed _ qi1 _ q89) :); have q91 := (Sync.br (@syncU z b) q88
                                                                          (@Plates.listed _ qi1 _ q89) :); (Preserves.between (@fx_mu _ qi1 b _ q88) (@fx_mu _ qi1 b _ q88) q90 q91 :) :);
                                                                          (@And.casesOn _ _ (fun x => Preserves (rx b (Slot.mu q85)) (rx b (Slot.mu q85)) (Plates.br z q85 q86)) q87 q93 :)
                                                                        exact fun (q1 : Probe) => have q97 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : Plot q4) => have q84 := (fun
                                                                          (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : NSA.Obj.El q6.obj → NSA.Obj.El q10) (q11 : Plot q8) => have q13 := (@legal_etch q12.G
                                                                          (Chassis.sigX z.toChassis) (Chassis.C z.toChassis) q6 :); have q14 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q6) (plot_id q6) :); have q15 := (Plot.app
                                                                          (@Sheets.legal_X true z.toSheets q6) (Plot.app (Plot.asLegal q5 q6) q14) :); have q18 := (fun (q16 : NSA.Obj.El q6.obj) => @instMulHy._proof_1 ℝ Real.instMul (Slot.t
                                                                          (q4 (ieval q7 q16))) (Slot.ell (q4 (ieval q7 q16))) :); have q19 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q6 :);
                                                                          have q21 := (fun (q20 : NSA.Obj.El q6.obj) => Slot.t._proof_1 (q4 (ieval q7 q20)) :); have q22 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q19 (Plot.app
                                                                          (Plot.asLegal q5 q6) q14) :); have q23 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.t (q4 (ieval q7 i))) q19
                                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 q22) :); have q25 := (fun (q24 : NSA.Obj.El q6.obj) => HB.ell._proof_1 (Slot.I (q4 (ieval q7 q24))) :); have q27 := (fun
                                                                          (q26 : NSA.Obj.El q6.obj) => Slot.I._proof_1 (q4 (ieval q7 q26)) :); have q28 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _ (fun i => Slot.I (q4
                                                                          (ieval q7 i))) q19 (@Transfer.Prog.plot_read _ _ _ _ _ _ q27 q22) :); have q29 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.ell (q4
                                                                          (ieval q7 i))) q23 (@Transfer.Prog.plot_read _ _ _ _ _ _ q25 q28) :); have q30 := (@Plot.app _ _ _ _ _ _ _ _ (@Sheets.legal_V false (sheets b) q6) (fun i => Slot.mu
                                                                          (q4 (ieval q7 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q18 q29) :); have q31 := (Plot.app (Plot.app (Plot.app (Plot.app q13 q15) q15) q30) q30 :);
                                                                          have q32 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_rx _ qi1 b q6) (fun i => Slot.mu (q4 (ieval q7 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q18 q29) :);
                                                                          have q33 := (Plot.app (@Plates.legal_br true z q6) (Plot.app (Plot.asLegal q5 q6) q14) :); have q34 := (Plot.app (Plot.app (Plot.app q31 q32) q32)
                                                                          (Plot.app q33 q11) :); have q36 := (fun (q35 : NSA.Obj.El q6.obj) => HB.b._proof_1 (Slot.I (q4 (ieval q7 q35))) :); have q37 := (@Transfer.Prog.plot_push _ _
                                                                          (fun ρ => ℝ) _ _ (fun i => Slot.b (q4 (ieval q7 i))) q19 (@Transfer.Prog.plot_read _ _ _ _ _ _ q36 q28) :); have q38 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                          (fixed ℝ)) (Params.slotCap q9) q6 :); have q39 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q37 q38) :);
                                                                          have q42 := (fun (q40 : NSA.Obj.El q6.obj) => @instInvHy._proof_1 ℝ Real.instInv (Slot.a (q4 (ieval q7 q40))) :); have q44 := (fun (q43 : NSA.Obj.El q6.obj) =>
                                                                          HB.a._proof_1 (Slot.I (q4 (ieval q7 q43))) :); have q45 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.a (q4 (ieval q7 i))) q19
                                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q44 q28) :); have q46 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q19 (@Transfer.Prog.plot_read _ _ _ _ _ _ q42 q45) :);
                                                                          have q47 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q46 q38) :); have q48 := (Transfer.Prog.plot_readProp _
                                                                          (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q23 q38) :); have q49 := (Plot.app (Plot.app (legal_and q6) q39) (Plot.app (Plot.app
                                                                          (legal_and q6) q47) q48) :); have q50 := (@Plot.app _ _ _ _ _ _ _ _ (legal_and q6) (fun i => Params.Live q9 (q4 (ieval q7 i))) q49 :); have q57 := (fun
                                                                          (q51 : NSA.Obj.El q6.obj) => @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.total (q8 q51)) q55 :); have q59 := (fun (q58 : NSA.Obj.El q6.obj) =>
                                                                          @NF.total._proof_1 q52 q53 q53 q54 (q8 q58) :); have q62 := (@legal_auto _ _ _ q61 (Transfer.Prog.push ((_ : (_ : Sigma q60) × Type) × Type) (fun ρ => Type)
                                                                          (GermKit.U.standard Type) (Transfer.Prog.push ((_ : Sigma q60) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push (Sigma q60) (fun ρ => Type)
                                                                          (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} q60 (fixed StationField) Transfer.Prog.empty q52) q54) q53) q53) q6 :); have q63 := (Transfer.Prog.plot_push _
                                                                          (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.2 ρ.1.1.1.2.K) q62 q11 :); have q64 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => NF.total (q8 i)) q19
                                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q59 q63) :); have q65 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) q55 q6 :);
                                                                          have q66 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q57 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q64 q65) :); have q67 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _
                                                                          (fun i => Params.priceB q9 (q8 i)) q19 q66 :); have q68 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) (Params.ledge q9) q6 :);
                                                                          have q69 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q67 q68) :); have q70 := (@Plot.app _ _ _ _ _ _ _ _ q50
                                                                          (fun i => Params.ListB q9 (q8 i)) q69 :); have q82 : (∀ (q71 : NSA.Obj.El q6.obj), Params.Live q9 (q4 (ieval q7 q71)) ∧ Params.ListB q9 (q8 q71) → Preserves (rx b
                                                                                                                      (Slot.mu (q4 (ieval q7 q71)))) (rx b (Slot.mu (q4 (ieval q7 q71)))) (Plates.br z (q4 (ieval q7 q71)) (q8 q71))) := (fun
                                                                          (q71 : NSA.Obj.El q6.obj) => let q73 := (q4 (ieval q7 q71) :); have q79 := (fun (q74 : Params.Live q9 q73) (q75 : Params.ListB q9 (q8 q71)) => have q76 := (Sync.br
                                                                          (@syncL z b) q74 (@Plates.listed _ qi1 _ q75) :); have q77 := (Sync.br (@syncU z b) q74 (@Plates.listed _ qi1 _ q75) :); (Preserves.between (@fx_mu _ qi1 b _ q74)
                                                                          (@fx_mu _ qi1 b _ q74) q76 q77 :) :); (fun (q72 : Params.Live q9 q73 ∧ Params.ListB q9 (q8 q71)) => @And.casesOn _ _ (fun x => Preserves (rx b (Slot.mu q73)) (rx b
                                                                          (Slot.mu q73)) (Plates.br z q73 (q8 q71))) q72 q79 :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q34 q70) q82 (@plot_proof q6 _ q82) :) :); (@plot_fun q2 (fun i =>
                                                                          NSA.Obj.El q10) (fun i x => Hom (Sheets.V (sheets b) (Slot.mu (q4 i))) (Sheets.V (sheets b) (Slot.mu (q4 i)))) (internalSpace Dyn) ((Chassis.C
                                                                          (sheets b).toChassis).zoneSpace) (fun i => instLawElInternalSpaceDyn q10) (fun i x => Hom.instLawZoneSpace) (fun i A => etch (rx b (Slot.mu (q4 i))) (rx b (Slot.mu
                                                                          (q4 i))) (Plates.br z (q4 i) A) (Params.Live q9 (q4 i) ∧ Params.ListB q9 A) (q95 (q4 i) A)) q84 :) :);
                                                                          (@plot_fun q1 (fun i => Slot) (fun i x => NSA.Obj.El q10 → Hom (Sheets.V (sheets b) (Slot.mu x)) (Sheets.V (sheets b) (Slot.mu x))) (internalSpace Dyn)
                                                                             (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@zoneSpace (Settings.G (Params.toSettings (Chassis.toParams (@Sheets.toChassis false (@sheets z b qi1)))))
                                                                             (Chassis.sigX (@Sheets.toChassis false (@sheets z b qi1))) (Chassis.C (@Sheets.toChassis false (@sheets z b qi1))))) (fun i => instLawElInternalSpaceDyn
                                                                             (fixed Stamp)) (fun i x => instLawForallHom) (fun i s A => etch (rx b (Slot.mu s)) (rx b (Slot.mu s)) (Plates.br z s A) (Params.Live q9 s ∧ Params.ListB q9 A)
                                                                             (q95 s A)) q97 :))

def etch_res (s t) :=
  etch (b.rx s.mu) (b.rx t.mu) (z.res s t)
    (z.Live s ∧ t ≤ s) (by
      rintro ⟨hs, ht⟩
      exact Preserves.between
        (b.fx_mu hs) (b.fx_mu (hs.mono ht))
        ((b.syncL.res hs ht).le)
        ((b.syncU.res hs ht).le))

theorem legal_etch_res : Legal b.etch_res := by unfold etch_res; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_etch J_1)
  (Plot.app (Sheets.legal_X z.toSheets J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :) :) :) (Plot.app (Sheets.legal_X z.toSheets J_1) a_1 :) :) (Plot.app (Sheets.legal_V (sheets b) J_1)
  (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1)
  (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1)
  (plot_id J_1) :) :)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read
  ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1)
  (plot_id J_1) :) :))))))) :) :) (Plot.app (Sheets.legal_V (sheets b) J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
  (legal_auto Transfer.Prog.empty J_1) a_1))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_1)
  (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) a_1)))))) :) :) (Plot.app (legal_rx b J_1)
  (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1)
  (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1)
  (plot_id J_1) :) :)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read
                                                                                                                                                  ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand)
                                                                                                                                                    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1)
                                                                                                                                                    (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1)
                                                                                                                                                    (plot_id J_1) :) :))))))) :) :) (Plot.app (legal_rx b J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) a_1))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) a_1)))))) :) :) (Plot.app (Plot.app (Plates.legal_res z J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :) :) a_1 :) :) (Plot.app (Plot.app (legal_and J_1) (Plot.app (Plot.app (legal_and J_1) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.b) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :)))))) (legal_auto (Params.slotCap z.toParams) J_1))) :) (Plot.app (Plot.app (legal_and J_1) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2⁻¹) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.a) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1)
                                                                                                                                                  (plot_id J_1) :) :)))))))) (legal_auto (Params.slotCap z.toParams) J_1))) :) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :)))) (legal_auto (Params.slotCap z.toParams) J_1))) :) :) :) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × Stamp) × Stamp) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Stamp) (fun ρ => Stamp) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) a_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :))) :) :) (plot_proof fun i a => And.casesOn a fun hs ht => Preserves.between (fx_mu b hs) (fx_mu b (Params.Live.mono hs ht)) (Eq.le (Sync.res b.syncL hs ht)) (Eq.le (Sync.res b.syncU hs ht))) :)

def etch_rad (s r) :=
  etch (b.rx s.mu) (b.rx s.mu) (z.rad s r)
    (z.Live s) (by
      intro hs
      exact Preserves.between
        (b.fx_mu hs) (b.fx_mu hs)
        ((b.syncL.cold hs).stable r)
        ((b.syncU.cold hs).stable r))

theorem legal_etch_rad : Legal b.etch_rad := by unfold etch_rad; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_etch J_1)
  (Plot.app (Sheets.legal_X z.toSheets J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :) :) :) (Plot.app (Sheets.legal_X z.toSheets J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
  (legal_ieval_const r J_1) (plot_id J_1) :) :) :) :) (Plot.app (Sheets.legal_V (sheets b) J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ)
  (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
  (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
  (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :))))))) :) :) (Plot.app (Sheets.legal_V (sheets b) J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ)
  (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp)
  (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :)))) (Transfer.Prog.plot_read
  ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :))))))) :) :) (Plot.app (legal_rx b J_1)
  (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1)
  (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
                                                                                                                                                  (legal_ieval_const r J_1) (plot_id J_1) :) :)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :))))))) :) :) (Plot.app (legal_rx b J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :))))))) :) :) (Plot.app (Plot.app (Plates.legal_rad z J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :) :) a_1 :) :) (Plot.app (Plot.app (legal_and J_1) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.b) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :)))))) (legal_auto (Params.slotCap z.toParams) J_1))) :) (Plot.app (Plot.app (legal_and J_1) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2⁻¹) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band)
                                                                                                                                                  (fun ρ => ℝ) (fun ρ => ρ.2.a) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band)
                                                                                                                                                    (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp)
                                                                                                                                                    (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
                                                                                                                                                    (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
                                                                                                                                                    (legal_ieval_const r J_1) (plot_id J_1) :) :)))))))) (legal_auto (Params.slotCap z.toParams) J_1))) :) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1) :) :)))) (legal_auto (Params.slotCap z.toParams) J_1))) :) :) :) (plot_proof fun i hs => Preserves.between (fx_mu b hs) (fx_mu b hs) (Reed.stable (Sync.cold b.syncL hs) (x_1 i)) (Reed.stable (Sync.cold b.syncU hs) (x_1 i))) :)

def etch_ey (s p x) :=
  etch (b.rf x p) (b.ry s p .canon) (z.ey s p x)
    (z.Live s ∧ z.Has p ∧ z.Slim x) (by
      rintro ⟨hs, hp, hx⟩
      exact Preserves.between
        (b.ff hx hp) (b.fy hs hp .canon)
        (b.syncL.ey hs hp (z.slim_width hx))
        (b.syncU.ey hs hp (z.slim_width hx)))

theorem legal_etch_ey : Legal b.etch_ey := by unfold etch_ey; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 =>
                                                         (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_etch J_2) (Plot.app (Plot.app (Sheets.legal_Vy z.toSheets J_2) a_2 :) (Plot.app
                                                           (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app
                                                           (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                           (plot_id J_2) :) :) :) (legal_auto Mode.canon J_2) :) :) (Plot.app (Plot.app (Sheets.legal_Vy (sheets b) J_2) a_2 :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
                                                           (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.app (Plot.app (legal_hot b J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                           (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) (legal_auto Mode.canon J_2) :) :)
                                                           (Plot.app (Plot.app (legal_rf b J_2) a_2 :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.app (Plot.app
                                                           (legal_ry b J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2)
                                                           (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) (legal_auto Mode.canon J_2) :) :) (Plot.app (Plot.app (Plot.app (Plates.legal_ey z J_2) (Plot.app (Plot.asLegal a J_2)
                                                           (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                           (plot_id J_2) :) :) :) a_2 :) :) (Plot.app (Plot.app (legal_and J_2) (Plot.app (Plot.app (legal_and J_2) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ =>
                                                           ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2)
                                                           (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.b) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_2)
                                                           (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_2)
                                                           (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :)))))) (legal_auto
                                                           (Params.slotCap z.toParams) J_2))) :) (Plot.app (Plot.app (legal_and J_2) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2)
                                                           (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read
                                                           ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ =>
                                                            ρ.2⁻¹) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.a) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :)))))))) (legal_auto (Params.slotCap z.toParams) J_2))) :) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :)))) (legal_auto (Params.slotCap z.toParams) J_2))) :) :) :) (Plot.app (Plot.app (legal_and J_2) (Transfer.Prog.plot_readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × ρ.1.2) (fun ρ => ρ.2 ∈ ρ.1.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset hPrimes) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty hPrimes) z.primes) J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :))) :) (Plot.app (Params.legal_slim z.toParams J_2) a_2 :) :) :) :) (plot_proof fun i a => And.casesOn a fun hs right => And.casesOn right fun hp hx => Preserves.between (ff b hx hp) (fy b hs hp Mode.canon) (Sync.ey b.syncL hs hp (Plates.slim_width z hx)) (Sync.ey b.syncU hs hp (Plates.slim_width z hx))) :)

def etch_resY (s t p m) :=
  etch (b.ry s p m) (b.ry t p m) (z.resY s t p m)
    (z.Live s ∧ z.Has p ∧ t ≤ s ∧ z.Board m) (by
      rintro ⟨hs, hp, ht, hm⟩
      exact Preserves.between
        (b.fy hs hp m) (b.fy (hs.mono ht) hp m)
        (b.syncL.resY hs hp ht (z.valid hm))
        (b.syncU.resY hs hp ht (z.valid hm)))

set_option maxRecDepth 100000 in
theorem legal_etch_resY : Legal b.etch_resY := by unfold etch_resY; (set_option backward.isDefEq.respectTransparency false in
                                                                              rename_i qi1
                                                                              let q6 := internalSpace Dyn
                                                                              let q19 := z.toParams
                                                                              let q20 := q19.toSettings
                                                                              let q21 := Chassis.H z.toChassis
                                                                              let q51 := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 ≤ ρ.2
                                                                              have q69 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2)))
                                                                              let q78 : (Hy ℝ) := hnatCast q20.n
                                                                              have q145 := fun (q124 : Slot) (q125 : Slot) (q126 : HPrime) (q127 : Mode)
                                                                                (q128 : Params.Live q19 q124 ∧ Settings.Has q20 q126 ∧ q125 ≤ q124 ∧ Params.Board q19 q127) => have q143 := (fun (q129 : Params.Live q19 q124)
                                                                                (q130 : Settings.Has q20 q126 ∧ q125 ≤ q124 ∧ Params.Board q19 q127) => have q141 := (fun (q131 : Settings.Has q20 q126)
                                                                                (q132 : q125 ≤ q124 ∧ Params.Board q19 q127) => have q139 := (fun (q133 : q125 ≤ q124) (q134 : Params.Board q19 q127) => have q135 := (@fy _ qi1 b _ _
                                                                                (Params.Live.mono q129 q133) q131 q127 :); have q136 := (@Sync.resY _ qi1 _ (@syncL z b) _ _ q129 q131 _ _ q133 (@Plates.valid _ qi1 _ q134) :);
                                                                                have q137 := (@Sync.resY _ qi1 _ (@syncU z b) _ _ q129 q131 _ _ q133 (@Plates.valid _ qi1 _ q134) :); (Preserves.between
                                                                                (@fy _ qi1 b _ _ q129 q131 q127) q135 q136 q137 :) :); (@And.casesOn _ _ (fun x => Preserves (ry b q124 q126 q127) (ry b q125 q126 q127)
                                                                                (Plates.resY z q124 q125 q126 q127)) q132 q139 :) :); (@And.casesOn _ _ (fun x => Preserves (ry b q124 q126 q127) (ry b q125 q126 q127)
                                                                                (Plates.resY z q124 q125 q126 q127)) q130 q141 :) :);
                                                                                (@And.casesOn _ _ (fun x => Preserves (ry b q124 q126 q127) (ry b q125 q126 q127) (Plates.resY z q124 q125 q126 q127)) q128 q143 :)
                                                                              let q148 := Space.hom q6 q21.zoneSpace
                                                                              let q151 := Space.hom q6 q148
                                                                              exact fun (q1 : Probe) => have q153 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : Plot q4) => have q150 := (fun
                                                                                (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → Slot) (q10 : Plot q9) => have q147 := (fun (q11 : Probe) (q12 : NSA.Obj.El
                                                                                (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → HPrime) (q14 : Plot q13) => have q123 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q11.obj))
                                                                                (q17 : NSA.Obj.El q15.obj → Mode) (q18 : Plot q17) => have q22 := (@legal_etch q20.G (Chassis.sigX z.toChassis) q21 q15 :); have q23 := (Plot.app
                                                                                (@legal_ieval_const q15.obj q11.obj q16 q15) (plot_id q15) :); have q24 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q15) q23 :); have q25 := (Plot.app
                                                                                (@legal_ieval_const q7.obj q2.obj q8 q15) q24 :); have q26 := (Plot.app (@Plates.legal_Y true z q15) (Plot.app (Plot.asLegal q5 q15) q25) :);
                                                                                have q27 := (Plot.app q26 (Plot.app (Plot.asLegal q14 q15) q23) :); have q28 := (Plot.app (@Plates.legal_Y true z q15) (Plot.app (Plot.asLegal q10 q15) q24) :);
                                                                                have q29 := (Plot.app q28 (Plot.app (Plot.asLegal q14 q15) q23) :); have q30 := (Plot.app (Plot.app q22 (Plot.app q27 q18)) (Plot.app q29 q18) :);
                                                                                have q31 := (Plot.app (@legal_hot _ qi1 b q15) (Plot.app (Plot.asLegal q5 q15) q25) :); have q32 := (Plot.app q31 (Plot.app (Plot.asLegal q14 q15) q23) :);
                                                                                have q33 := (Plot.app (Plot.app q30 (Plot.app q32 q18)) (@Plot.app q15 _ _ q6 _ _ _ _ (@Plot.app q15 _ _ q6 _ _ _ _ (@Plot.app q15 _ _ q6 _ _ _ _
                                                                                (@legal_hot _ qi1 b q15) _ (Plot.app (Plot.asLegal q10 q15) q24)) _ (Plot.app (Plot.asLegal q14 q15) q23)) _ q18) :); have q34 := (Plot.app
                                                                                (@legal_ry _ qi1 b q15) (Plot.app (Plot.asLegal q5 q15) q25) :); have q35 := (Plot.app q34 (Plot.app (Plot.asLegal q14 q15) q23) :); have q36 := (Plot.app
                                                                                (Plot.app q33 (Plot.app q35 q18)) (@Plot.app q15 _ _ q6 _ _ _ _ (@Plot.app q15 _ _ q6 _ _ _ _ (@Plot.app q15 _ _ q6 _ _ _ _ (@legal_ry _ qi1 b q15) _ (Plot.app
                                                                                (Plot.asLegal q10 q15) q24)) _ (Plot.app (Plot.asLegal q14 q15) q23)) _ q18) :); have q37 := (Plot.app (@Plates.legal_resY true z q15) (Plot.app
                                                                                (Plot.asLegal q5 q15) q25) :); have q38 := (Plot.app q37 (Plot.app (Plot.asLegal q10 q15) q24) :); have q39 := (Plot.app q38 (Plot.app
                                                                                (Plot.asLegal q14 q15) q23) :); have q40 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q15 :); have q43 := (fun
                                                                                (q41 : NSA.Obj.El q15.obj) => HB.b._proof_1 (Slot.I (q4 (ieval q8 (ieval q12 (ieval q16 q41))))) :); have q46 := (fun (q44 : NSA.Obj.El q15.obj) =>
                                                                                Slot.I._proof_1 (q4 (ieval q8 (ieval q12 (ieval q16 q44)))) :); have q47 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q40 (Plot.app
                                                                                (Plot.asLegal q5 q15) q25) :); have q48 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _ (fun i => Slot.I (q4 (ieval q8 (ieval q12 (ieval q16 i))))) q40
                                                                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q46 q47) :); have q49 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.b (q4 (ieval q8 (ieval q12
                                                                                (ieval q16 i))))) q40 (@Transfer.Prog.plot_read _ _ _ _ _ _ q43 q48) :); have q50 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ))
                                                                                (Params.slotCap q19) q15 :); have q52 := (Transfer.Prog.plot_readProp _ q51 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q49 q50) :); have q55 := (fun
                                                                                (q53 : NSA.Obj.El q15.obj) => @instInvHy._proof_1 ℝ Real.instInv (Slot.a (q4 (ieval q8 (ieval q12 (ieval q16 q53))))) :); have q58 := (fun
                                                                                (q56 : NSA.Obj.El q15.obj) => HB.a._proof_1 (Slot.I (q4 (ieval q8 (ieval q12 (ieval q16 q56))))) :); have q59 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _
                                                                                (fun i => Slot.a (q4 (ieval q8 (ieval q12 (ieval q16 i))))) q40 (@Transfer.Prog.plot_read _ _ _ _ _ _ q58 q48) :); have q60 := (Transfer.Prog.plot_push _
                                                                                (fun ρ => ℝ) q40 (@Transfer.Prog.plot_read _ _ _ _ _ _ q55 q59) :); have q61 := (Transfer.Prog.plot_readProp _ q51 (Transfer.Prog.plot_push _ (fun ρ =>
                                                                                ℝ) q60 q50) :); have q64 := (fun (q62 : NSA.Obj.El q15.obj) => Slot.t._proof_1 (q4 (ieval q8 (ieval q12 (ieval q16 q62)))) :);
                                                                                have q65 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.t (q4 (ieval q8 (ieval q12 (ieval q16 i))))) q40
                                                                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q64 q47) :); have q66 := (Transfer.Prog.plot_readProp _ q51 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q65 q50) :);
                                                                                have q67 := (Plot.app (Plot.app (legal_and q15) q52) (Plot.app (Plot.app (legal_and q15) q61) q66) :); have q68 := (@Plot.app _ _ _ _ _ _ _ _ (legal_and q15)
                                                                                (fun i => Params.Live q19 (q4 (ieval q8 (ieval q12 (ieval q16 i))))) q67 :); have q70 := (@legal_auto _ _ _ q69 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                                                                (fun ρ => Finset ρ.2) (HFinset hPrimes) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty hPrimes) q20.primes) q15 :);
                                                                                have q71 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q70 (Plot.app (Plot.asLegal q14 q15) q23) :); have q72 := (Transfer.Prog.plot_readProp _ (fun ρ =>
                                                                                ρ.2 ∈ ρ.1.2) q71 :); have q73 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q40 (Plot.app (Plot.asLegal q10 q15) q24) :);
                                                                                have q74 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q73 (Plot.app (Plot.asLegal q5 q15) q25) :); have q75 := (Transfer.Prog.plot_readProp _ (fun ρ =>
                                                                                ρ.1.2 ≤ ρ.2) q74 :); have q76 := (@legal_abs ℝ Real.linearOrder Real.instAddGroup q15 :); have q80 := (fun (q77 : NSA.Obj.El q15.obj) =>
                                                                                @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hintCast (Mode.shift (q17 q77))) q78 :); have q83 := (fun (q81 : NSA.Obj.El q15.obj) =>
                                                                                @hintCast._proof_1 ℝ Real.instIntCast (Mode.shift (q17 q81)) :); have q85 := (fun (q84 : NSA.Obj.El q15.obj) => Mode.shift._proof_1 (q17 q84) :);
                                                                                have q86 := (Transfer.Prog.plot_push _ (fun ρ => Gauge) q40 q18 :); have q87 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => Mode.shift (q17 i)) q40
                                                                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q85 q86) :); have q88 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => hintCast (Mode.shift (q17 i))) q40
                                                                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q83 q87) :); have q89 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) q78 q15 :);
                                                                                have q90 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q80 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q88 q89) :); have q91 := (@Plot.app _ _ _ _ _ _ _ _ q76 (fun i =>
                                                                                Params.load q19 (Mode.shift (q17 i))) q90 :); have q92 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) (Params.ledge q19) q15 :);
                                                                                have q93 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q40 q91) q92 :); have q94 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                                                (legal_and q15) q75) (fun i => Params.Board q19 (q17 i)) (Transfer.Prog.plot_readProp _ q51 q93) :); have q95 := (Plot.app q68 (Plot.app (Plot.app
                                                                                (legal_and q15) q72) q94) :); have q121 : (∀ (q96 : NSA.Obj.El q15.obj), Params.Live q19 (q4 (ieval q8 (ieval q12 (ieval q16 q96)))) ∧ Settings.Has q20 (q13
                                                                                                                (ieval q16 q96)) ∧ q9 (ieval q12 (ieval q16 q96)) ≤ q4 (ieval q8 (ieval q12 (ieval q16 q96))) ∧ Params.Board q19
                                                                                                                (q17 q96) → Preserves (ry b (q4 (ieval q8 (ieval q12 (ieval q16 q96)))) (q13 (ieval q16 q96)) (q17 q96)) (ry b (q9 (ieval q12
                                                                                                                (ieval q16 q96))) (q13 (ieval q16 q96)) (q17 q96)) (Plates.resY z (q4 (ieval q8 (ieval q12 (ieval q16 q96)))) (q9 (ieval q12
                                                                                                                (ieval q16 q96))) (q13 (ieval q16 q96)) (q17 q96))) := (fun (q96 : NSA.Obj.El q15.obj) => let q98 := (q4 (ieval q8 (ieval q12
                                                                                (ieval q16 q96))) :); let q99 := (q13 (ieval q16 q96) :); let q100 := (q9 (ieval q12 (ieval q16 q96)) :); let q112 := (ry b q98 q99 (q17 q96) :);
                                                                                let q113 := (ry b q100 q99 (q17 q96) :); let q114 := (Plates.resY z q98 q100 q99 (q17 q96) :); have q118 := (fun (q101 : Params.Live q19 q98)
                                                                                (q102 : Settings.Has q20 q99 ∧ q100 ≤ q98 ∧ Params.Board q19 (q17 q96)) => have q116 := (fun (q103 : Settings.Has q20 q99) (q104 : q100 ≤ q98 ∧ Params.Board q19
                                                                                (q17 q96)) => have q111 := (fun (q105 : q100 ≤ q98) (q106 : Params.Board q19 (q17 q96)) => have q107 := (@fy _ qi1 b _ _ (Params.Live.mono q101 q105) q103
                                                                                (q17 q96) :); have q108 := (@Sync.resY _ qi1 _ (@syncL z b) _ _ q101 q103 _ _ q105 (@Plates.valid _ qi1 _ q106) :); have q109 := (@Sync.resY _ qi1 _
                                                                                (@syncU z b) _ _ q101 q103 _ _ q105 (@Plates.valid _ qi1 _ q106) :); (Preserves.between (@fy _ qi1 b _ _ q101 q103 (q17 q96)) q107 q108 q109 :) :);
                                                                                (@And.casesOn _ _ (fun x => Preserves q112 q113 q114) q104 q111 :) :); (@And.casesOn _ _ (fun x => Preserves q112 q113 q114) q102 q116 :) :); (fun
                                                                                (q97 : Params.Live q19 q98 ∧ Settings.Has q20 q99 ∧ q100 ≤ q98 ∧ Params.Board q19 (q17 q96)) => @And.casesOn _ _ (fun x =>
                                                                                Preserves q112 q113 q114) q97 q118 :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q36 (Plot.app q39 q18)) q95) q121 (@plot_proof q15 _ q121) :) :);
                                                                                (@plot_fun q11 (fun i => Mode) (fun i x => Hom (hot b (q4 (ieval q8 (ieval q12 i))) (q13 i) x) (hot b (q9 (ieval q12 i)) (q13 i) x)) q6 q21.zoneSpace (fun i =>
                                                                                instLawElInternalSpaceDyn (fixed Gauge)) (fun i x => Hom.instLawZoneSpace) (fun i m => etch (ry b (q4 (ieval q8 (ieval q12 i))) (q13 i) m) (ry b (q9
                                                                                (ieval q12 i)) (q13 i) m) (Plates.resY z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i) m) (Params.Live q19 (q4 (ieval q8
                                                                                (ieval q12 i))) ∧ Settings.Has q20 (q13 i) ∧ q9 (ieval q12 i) ≤ q4 (ieval q8 (ieval q12 i)) ∧ Params.Board q19 m) (q145 (q4 (ieval q8 (ieval q12 i))) (q9
                                                                                (ieval q12 i)) (q13 i) m)) q123 :) :); (@plot_fun q7 (fun i => HPrime) (fun i x => (m : Mode) → Hom (hot b (q4 (ieval q8 i)) x m) (hot b (q9 i) x m)) q6 q148
                                                                                (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => instLawForallHom) (fun i p m => etch (ry b (q4 (ieval q8 i)) p m) (ry b (q9 i) p m) (Plates.resY z (q4
                                                                                (ieval q8 i)) (q9 i) p m) (Params.Live q19 (q4 (ieval q8 i)) ∧ Settings.Has q20 p ∧ q9 i ≤ q4 (ieval q8 i) ∧ Params.Board q19 m) (q145 (q4 (ieval q8 i))
                                                                                (q9 i) p m)) q147 :) :); (@plot_fun q2 (fun i => Slot) (fun i x => (p : HPrime) → (m : Mode) → Hom (hot b (q4 i) p m) (hot b x p m)) q6 q151 (fun i =>
                                                                                instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun i t p m => etch (ry b (q4 i) p m) (ry b t p m) (Plates.resY z (q4 i) t p m)
                                                                                (Params.Live q19 (q4 i) ∧ Settings.Has q20 p ∧ t ≤ q4 i ∧ Params.Board q19 m) (q145 (q4 i) t p m)) q150 :) :);
                                                                                (@plot_fun q1 (fun i => Slot) (fun i x => (t : Slot) → (p : HPrime) → (m : Mode) → Hom (hot b x p m) (hot b t p m)) q6 (Space.hom q6 q151) (fun i =>
                                                                                   instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun i s t p m => etch (ry b s p m) (ry b t p m) (Plates.resY z s t p m)
                                                                                   (Params.Live q19 s ∧ Settings.Has q20 p ∧ t ≤ s ∧ Params.Board q19 m) (q145 s t p m)) q153 :))

def etch_radY (s p m r) :=
  etch (b.ry s p m) (b.ry s p m) (z.radY s p m r)
    (z.Live s ∧ z.Has p ∧ z.Board m) (by
      rintro ⟨hs, hp, hm⟩
      exact Preserves.between
        (b.fy hs hp m) (b.fy hs hp m)
        ((b.syncL.hot hs hp (z.valid hm)).stable r)
        ((b.syncU.hot hs hp (z.valid hm)).stable r))

set_option maxRecDepth 100000 in
theorem legal_etch_radY : Legal b.etch_radY := by unfold etch_radY; (set_option backward.isDefEq.respectTransparency false in
                                                                              rename_i qi1
                                                                              let q6 := internalSpace Dyn
                                                                              let q18 := fixed ℝ
                                                                              let q20 := z.toParams
                                                                              let q21 := q20.toSettings
                                                                              let q22 := Chassis.H z.toChassis
                                                                              let q52 := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 ≤ ρ.2
                                                                              have q70 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2)))
                                                                              let q76 : (Hy ℝ) := hnatCast q21.n
                                                                              have q129 := fun (q115 : Slot) (q116 : HPrime) (q117 : Mode) (q118 : NSA.Obj.El q18)
                                                                                (q119 : Params.Live q20 q115 ∧ Settings.Has q21 q116 ∧ Params.Board q20 q117) => have q127 := (fun (q120 : Params.Live q20 q115)
                                                                                (q121 : Settings.Has q21 q116 ∧ Params.Board q20 q117) => have q125 := (fun (q122 : Settings.Has q21 q116) (q123 : Params.Board q20 q117) => Preserves.between
                                                                                (@fy _ qi1 b _ _ q120 q122 q117) (@fy _ qi1 b _ _ q120 q122 q117) (@Reed.stable _ _ q22 q115 _ _ _ _ _ (@Sync.hot z qi1 _ (@syncL z b) q115 q120 q116 q122 q117
                                                                                (@Plates.valid z qi1 q117 q123)) q118) (@Reed.stable _ _ q22 q115 _ _ _ _ _ (@Sync.hot z qi1 _ (@syncU z b) q115 q120 q116 q122 q117
                                                                                (@Plates.valid z qi1 q117 q123)) q118) :); (@And.casesOn _ _ (fun x => Preserves (ry b q115 q116 q117) (ry b q115 q116 q117)
                                                                                (Plates.radY z q115 q116 q117 q118)) q121 q125 :) :);
                                                                                (@And.casesOn _ _ (fun x => Preserves (ry b q115 q116 q117) (ry b q115 q116 q117) (Plates.radY z q115 q116 q117 q118)) q119 q127 :)
                                                                              let q132 := Space.hom q6 q22.zoneSpace
                                                                              let q135 := Space.hom q6 q132
                                                                              exact fun (q1 : Probe) => have q137 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : Plot q4) => have q134 := (fun
                                                                                (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → HPrime) (q10 : Plot q9) => have q131 := (fun (q11 : Probe) (q12 : NSA.Obj.El
                                                                                (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → Mode) (q14 : Plot q13) => have q114 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q11.obj))
                                                                                (q17 : NSA.Obj.El q15.obj → NSA.Obj.El q18) (q19 : Plot q17) => have q23 := (@legal_etch q21.G (Chassis.sigX z.toChassis) q22 q15 :); have q24 := (Plot.app
                                                                                (@legal_ieval_const q15.obj q11.obj q16 q15) (plot_id q15) :); have q25 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q15) q24 :); have q26 := (Plot.app
                                                                                (@legal_ieval_const q7.obj q2.obj q8 q15) q25 :); have q27 := (Plot.app (@Plates.legal_Y true z q15) (Plot.app (Plot.asLegal q5 q15) q26) :);
                                                                                have q28 := (Plot.app q27 (Plot.app (Plot.asLegal q10 q15) q25) :); have q29 := (Plot.app q28 (Plot.app (Plot.asLegal q14 q15) q24) :); have q30 := (Plot.app
                                                                                (@legal_hot _ qi1 b q15) (Plot.app (Plot.asLegal q5 q15) q26) :); have q31 := (Plot.app q30 (Plot.app (Plot.asLegal q10 q15) q25) :); have q32 := (Plot.app q31
                                                                                (Plot.app (Plot.asLegal q14 q15) q24) :); have q33 := (Plot.app (Plot.app (Plot.app (Plot.app q23 q29) q29) q32) q32 :); have q34 := (Plot.app
                                                                                (@legal_ry _ qi1 b q15) (Plot.app (Plot.asLegal q5 q15) q26) :); have q35 := (Plot.app q34 (Plot.app (Plot.asLegal q10 q15) q25) :); have q36 := (Plot.app q35
                                                                                (Plot.app (Plot.asLegal q14 q15) q24) :); have q37 := (Plot.app (@Plates.legal_radY true z q15) (Plot.app (Plot.asLegal q5 q15) q26) :);
                                                                                have q38 := (Plot.app q37 (Plot.app (Plot.asLegal q10 q15) q25) :); have q39 := (Plot.app q38 (Plot.app (Plot.asLegal q14 q15) q24) :); have q40 := (Plot.app
                                                                                (Plot.app (Plot.app q33 q36) q36) (Plot.app q39 q19) :); have q41 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q15 :);
                                                                                have q44 := (fun (q42 : NSA.Obj.El q15.obj) => HB.b._proof_1 (Slot.I (q4 (ieval q8 (ieval q12 (ieval q16 q42))))) :); have q47 := (fun
                                                                                (q45 : NSA.Obj.El q15.obj) => Slot.I._proof_1 (q4 (ieval q8 (ieval q12 (ieval q16 q45)))) :); have q48 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q41
                                                                                (Plot.app (Plot.asLegal q5 q15) q26) :); have q49 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _ (fun i => Slot.I (q4 (ieval q8 (ieval q12
                                                                                (ieval q16 i))))) q41 (@Transfer.Prog.plot_read _ _ _ _ _ _ q47 q48) :); have q50 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.b (q4
                                                                                (ieval q8 (ieval q12 (ieval q16 i))))) q41 (@Transfer.Prog.plot_read _ _ _ _ _ _ q44 q49) :); have q51 := (@legal_auto _ _ _ (NSA.instAllLegalEl q18)
                                                                                (Params.slotCap q20) q15 :); have q53 := (Transfer.Prog.plot_readProp _ q52 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q50 q51) :); have q56 := (fun
                                                                                (q54 : NSA.Obj.El q15.obj) => @instInvHy._proof_1 ℝ Real.instInv (Slot.a (q4 (ieval q8 (ieval q12 (ieval q16 q54))))) :); have q59 := (fun
                                                                                (q57 : NSA.Obj.El q15.obj) => HB.a._proof_1 (Slot.I (q4 (ieval q8 (ieval q12 (ieval q16 q57))))) :); have q60 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _
                                                                                (fun i => Slot.a (q4 (ieval q8 (ieval q12 (ieval q16 i))))) q41 (@Transfer.Prog.plot_read _ _ _ _ _ _ q59 q49) :); have q61 := (Transfer.Prog.plot_push _
                                                                                (fun ρ => ℝ) q41 (@Transfer.Prog.plot_read _ _ _ _ _ _ q56 q60) :); have q62 := (Transfer.Prog.plot_readProp _ q52 (Transfer.Prog.plot_push _ (fun ρ =>
                                                                                ℝ) q61 q51) :); have q65 := (fun (q63 : NSA.Obj.El q15.obj) => Slot.t._proof_1 (q4 (ieval q8 (ieval q12 (ieval q16 q63)))) :);
                                                                                have q66 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.t (q4 (ieval q8 (ieval q12 (ieval q16 i))))) q41
                                                                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q65 q48) :); have q67 := (Transfer.Prog.plot_readProp _ q52 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q66 q51) :);
                                                                                have q68 := (Plot.app (Plot.app (legal_and q15) q53) (Plot.app (Plot.app (legal_and q15) q62) q67) :); have q69 := (@Plot.app _ _ _ _ _ _ _ _ (legal_and q15)
                                                                                (fun i => Params.Live q20 (q4 (ieval q8 (ieval q12 (ieval q16 i))))) q68 :); have q71 := (@legal_auto _ _ _ q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                                                                (fun ρ => Finset ρ.2) (HFinset hPrimes) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty hPrimes) q21.primes) q15 :);
                                                                                have q72 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q71 (Plot.app (Plot.asLegal q10 q15) q25) :); have q73 := (Transfer.Prog.plot_readProp _ (fun ρ =>
                                                                                ρ.2 ∈ ρ.1.2) q72 :); have q74 := (@legal_abs ℝ Real.linearOrder Real.instAddGroup q15 :); have q78 := (fun (q75 : NSA.Obj.El q15.obj) =>
                                                                                @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hintCast (Mode.shift (q13 (ieval q16 q75)))) q76 :); have q81 := (fun (q79 : NSA.Obj.El q15.obj) =>
                                                                                @hintCast._proof_1 ℝ Real.instIntCast (Mode.shift (q13 (ieval q16 q79))) :); have q83 := (fun (q82 : NSA.Obj.El q15.obj) => Mode.shift._proof_1 (q13
                                                                                (ieval q16 q82)) :); have q84 := (Transfer.Prog.plot_push _ (fun ρ => Gauge) q41 (Plot.app (Plot.asLegal q14 q15) q24) :);
                                                                                have q85 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => Mode.shift (q13 (ieval q16 i))) q41 (@Transfer.Prog.plot_read _ _ _ _ _ _ q83 q84) :);
                                                                                have q86 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => hintCast (Mode.shift (q13 (ieval q16 i)))) q41
                                                                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q81 q85) :); have q87 := (@legal_auto _ _ _ (NSA.instAllLegalEl q18) q76 q15 :);
                                                                                have q88 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q78 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q86 q87) :); have q89 := (@Plot.app _ _ _ _ _ _ _ _ q74 (fun i =>
                                                                                Params.load q20 (Mode.shift (q13 (ieval q16 i)))) q88 :); have q90 := (@legal_auto _ _ _ (NSA.instAllLegalEl q18) (Params.ledge q20) q15 :);
                                                                                have q91 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q41 q89) q90 :); have q92 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                                                (legal_and q15) q73) (fun i => Params.Board q20 (q13 (ieval q16 i))) (Transfer.Prog.plot_readProp _ q52 q91) :);
                                                                                have q112 : (∀ (q93 : NSA.Obj.El q15.obj), Params.Live q20 (q4 (ieval q8 (ieval q12 (ieval q16 q93)))) ∧ Settings.Has q21 (q9 (ieval q12
                                                                                  (ieval q16 q93))) ∧ Params.Board q20 (q13 (ieval q16 q93)) → Preserves (ry b (q4 (ieval q8 (ieval q12 (ieval q16 q93)))) (q9 (ieval q12 (ieval q16 q93))) (q13
                                                                                  (ieval q16 q93))) (ry b (q4 (ieval q8 (ieval q12 (ieval q16 q93)))) (q9 (ieval q12 (ieval q16 q93))) (q13 (ieval q16 q93))) (Plates.radY z (q4 (ieval q8
                                                                                  (ieval q12 (ieval q16 q93)))) (q9 (ieval q12 (ieval q16 q93))) (q13 (ieval q16 q93)) (q17 q93))) := (fun (q93 : NSA.Obj.El q15.obj) => let q95 := (q4
                                                                                (ieval q8 (ieval q12 (ieval q16 q93))) :); let q96 := (q9 (ieval q12 (ieval q16 q93)) :); let q97 := (q13 (ieval q16 q93) :); let q106 := (ry b q95 q96 q97 :);
                                                                                let q107 := (Plates.radY z q95 q96 q97 (q17 q93) :); have q109 := (fun (q98 : Params.Live q20 q95) (q99 : Settings.Has q21 q96 ∧ Params.Board q20 q97) =>
                                                                                have q105 := (fun (q100 : Settings.Has q21 q96) (q101 : Params.Board q20 q97) => have q102 := (@Sync.hot _ qi1 _ (@syncL z b) _ q98 _ q100 _
                                                                                (@Plates.valid _ qi1 _ q101) :); have q103 := (@Sync.hot _ qi1 _ (@syncU z b) _ q98 _ q100 _ (@Plates.valid _ qi1 _ q101) :); (Preserves.between
                                                                                (@fy _ qi1 b _ _ q98 q100 q97) (@fy _ qi1 b _ _ q98 q100 q97) (Reed.stable q102 (q17 q93)) (Reed.stable q103 (q17 q93)) :) :); (@And.casesOn _ _ (fun x =>
                                                                                Preserves q106 q106 q107) q99 q105 :) :); (fun (q94 : Params.Live q20 q95 ∧ Settings.Has q21 q96 ∧ Params.Board q20 q97) => @And.casesOn _ _ (fun x =>
                                                                                Preserves q106 q106 q107) q94 q109 :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q40 (Plot.app q69 q92)) q112 (@plot_proof q15 _ q112) :) :); (@plot_fun q11
                                                                                (fun i => NSA.Obj.El q18) (fun i x => Hom (hot b (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i)) (hot b (q4 (ieval q8 (ieval q12 i))) (q9
                                                                                (ieval q12 i)) (q13 i))) q6 q22.zoneSpace (fun i => instLawElInternalSpaceDyn q18) (fun i x => Hom.instLawZoneSpace) (fun i r => etch (ry b (q4 (ieval q8
                                                                                (ieval q12 i))) (q9 (ieval q12 i)) (q13 i)) (ry b (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i)) (Plates.radY z (q4 (ieval q8 (ieval q12 i))) (q9
                                                                                (ieval q12 i)) (q13 i) r) (Params.Live q20 (q4 (ieval q8 (ieval q12 i))) ∧ Settings.Has q21 (q9 (ieval q12 i)) ∧ Params.Board q20 (q13 i)) (q129 (q4 (ieval q8
                                                                                (ieval q12 i))) (q9 (ieval q12 i)) (q13 i) r)) q114 :) :); (@plot_fun q7 (fun i => Mode) (fun i x => NSA.Obj.El q18 → Hom (hot b (q4 (ieval q8 i)) (q9 i) x)
                                                                                (hot b (q4 (ieval q8 i)) (q9 i) x)) q6 q132 (fun i => instLawElInternalSpaceDyn (fixed Gauge)) (fun i x => instLawForallHom) (fun i m r => etch (ry b (q4
                                                                                (ieval q8 i)) (q9 i) m) (ry b (q4 (ieval q8 i)) (q9 i) m) (Plates.radY z (q4 (ieval q8 i)) (q9 i) m r) (Params.Live q20 (q4 (ieval q8 i)) ∧ Settings.Has q21
                                                                                (q9 i) ∧ Params.Board q20 m) (q129 (q4 (ieval q8 i)) (q9 i) m r)) q131 :) :); (@plot_fun q2 (fun i => HPrime) (fun i x => (m : Mode) → NSA.Obj.El q18 → Hom
                                                                                (hot b (q4 i) x m) (hot b (q4 i) x m)) q6 q135 (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => instLawForallHom) (fun i p m r => etch (ry b (q4 i) p m)
                                                                                (ry b (q4 i) p m) (Plates.radY z (q4 i) p m r) (Params.Live q20 (q4 i) ∧ Settings.Has q21 p ∧ Params.Board q20 m) (q129 (q4 i) p m r)) q134 :) :);
                                                                                (@plot_fun q1 (fun i => Slot) (fun i x => (p : HPrime) → (m : Mode) → NSA.Obj.El q18 → Hom (hot b x p m) (hot b x p m)) q6 (Space.hom q6 q135) (fun i =>
                                                                                   instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun i s p m r => etch (ry b s p m) (ry b s p m) (Plates.radY z s p m r)
                                                                                   (Params.Live q20 s ∧ Settings.Has q21 p ∧ Params.Board q20 m) (q129 s p m r)) q137 :))

def etch_fly (s p m n A) :=
  etch (b.ry s p m) (b.ry s p n) (z.fly s p m n A)
    (z.Live s ∧ z.Has p ∧ z.Board m ∧ z.Board n ∧ z.Flies s p m n A) (by
      rintro ⟨hs, hp, hm, hn, hf⟩
      exact Preserves.between
        (b.fy hs hp m) (b.fy hs hp n)
        (b.syncL.fly hs hp (z.valid hm) (z.valid hn) hf)
        (b.syncU.fly hs hp (z.valid hm) (z.valid hn) hf))

set_option maxRecDepth 100000 in
theorem legal_etch_fly : Legal b.etch_fly := by unfold etch_fly; (set_option backward.isDefEq.respectTransparency false in
                                                                           rename_i qi1
                                                                           let q6 := internalSpace Dyn
                                                                           let q22 := z.toParams
                                                                           let q24 := q22.toSettings
                                                                           let q25 := Chassis.H z.toChassis
                                                                           let q58 := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 ≤ ρ.2
                                                                           have q77 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2)))
                                                                           let q83 : (Hy ℝ) := hnatCast q24.n
                                                                           let q116 := fun (ρ : PUnit.{1}) => StationField
                                                                           let q117 := fun (ρ : (_ : Sigma q116) × Type) => Stamp → (p : Nat.Primes) → Gauge → Gauge → (FinEmb ρ.1.2.K p → Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) → Prop
                                                                           let q123 := fun (ρ : (_ : (_ : (_ : (_ : Sigma q117) × Stamp) × Nat.Primes) × Gauge) × Gauge) =>
                                                                             FinEmb ρ.1.1.1.1.1.1.2.K ρ.1.1.2 → Gal(ρ.1.1.1.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.1.2.K
                                                                           have q186 : (∀ (q160 : Slot) (q161 : HPrime) (q162 q163 : Mode) (q164 : NSA.Obj.El
                                                                             (Params.localMat q22 q161)), Params.Live q22 q160 ∧ Settings.Has q24 q161 ∧ Params.Board q22 q162 ∧ Params.Board q22 q163 ∧ Plates.Flies z q160 q161 q162 q163 q164 → Preserves
                                                                             (ry b q160 q161 q162) (ry b q160 q161 q163) (Plates.fly z q160 q161 q162 q163 q164)) := fun (q160 : Slot) (q161 : HPrime) (q162 : Mode) (q163 : Mode)
                                                                             (q164 : NSA.Obj.El (Params.localMat q22 q161))
                                                                             (q165 : Params.Live q22 q160 ∧ Settings.Has q24 q161 ∧ Params.Board q22 q162 ∧ Params.Board q22 q163 ∧ Plates.Flies z q160 q161 q162 q163 q164) =>
                                                                             let q178 := (Plates.fly z q160 q161 q162 q163 q164 :); have q184 := (fun (q166 : Params.Live q22 q160)
                                                                             (q167 : Settings.Has q24 q161 ∧ Params.Board q22 q162 ∧ Params.Board q22 q163 ∧ Plates.Flies z q160 q161 q162 q163 q164) => have q182 := (fun
                                                                             (q168 : Settings.Has q24 q161) (q169 : Params.Board q22 q162 ∧ Params.Board q22 q163 ∧ Plates.Flies z q160 q161 q162 q163 q164) => have q180 := (fun
                                                                             (q170 : Params.Board q22 q162) (q171 : Params.Board q22 q163 ∧ Plates.Flies z q160 q161 q162 q163 q164) => have q177 := (fun (q172 : Params.Board q22 q163)
                                                                             (q173 : Plates.Flies z q160 q161 q162 q163 q164) => have q174 := (@Sync.fly _ qi1 _ (@syncL z b) _ _ q166 q168 _ _ _ (@Plates.valid _ qi1 _ q170)
                                                                             (@Plates.valid _ qi1 _ q172) q173 :); have q175 := (@Sync.fly _ qi1 _ (@syncU z b) _ _ q166 q168 _ _ _ (@Plates.valid _ qi1 _ q170)
                                                                             (@Plates.valid _ qi1 _ q172) q173 :); (Preserves.between (@fy _ qi1 b _ _ q166 q168 q162) (@fy _ qi1 b _ _ q166 q168 q163) q174 q175 :) :); (@And.casesOn _ _
                                                                             (fun x => Preserves (ry b q160 q161 q162) (ry b q160 q161 q163) q178) q171 q177 :) :); (@And.casesOn _ _ (fun x => Preserves (ry b q160 q161 q162)
                                                                             (ry b q160 q161 q163) q178) q169 q180 :) :); (@And.casesOn _ _ (fun x => Preserves (ry b q160 q161 q162) (ry b q160 q161 q163) q178) q167 q182 :) :);
                                                                             (@And.casesOn _ _ (fun x => Preserves (ry b q160 q161 q162) (ry b q160 q161 q163) q178) q165 q184 :)
                                                                           let q189 := Space.hom q6 q25.zoneSpace
                                                                           let q192 := Space.hom q6 q189
                                                                           let q195 := Space.hom q6 q192
                                                                           exact fun (q1 : Probe) => have q197 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : Plot q4) => have q194 := (fun
                                                                             (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → HPrime) (q10 : Plot q9) => have q191 := (fun (q11 : Probe) (q12 : NSA.Obj.El
                                                                             (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → Mode) (q14 : Plot q13) => have q188 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q11.obj))
                                                                             (q17 : NSA.Obj.El q15.obj → Mode) (q18 : Plot q17) => have q159 := (fun (q19 : Probe) (q20 : NSA.Obj.El (Arr q19.obj q15.obj))
                                                                             (q21 : (j : NSA.Obj.El q19.obj) → NSA.Obj.El (Params.localMat q22 (q9 (ieval q12 (ieval q16 (ieval q20 j)))))) (q23 : Plot q21) => have q26 := (@legal_etch q24.G
                                                                             (Chassis.sigX z.toChassis) q25 q19 :); have q27 := (Plot.app (@legal_ieval_const q19.obj q15.obj q20 q19) (plot_id q19) :); have q28 := (Plot.app
                                                                             (@legal_ieval_const q15.obj q11.obj q16 q19) q27 :); have q29 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q19) q28 :); have q30 := (Plot.app
                                                                             (@legal_ieval_const q7.obj q2.obj q8 q19) q29 :); have q31 := (Plot.app (@Plates.legal_Y true z q19) (Plot.app (Plot.asLegal q5 q19) q30) :);
                                                                             have q32 := (Plot.app q31 (Plot.app (Plot.asLegal q10 q19) q29) :); have q33 := (Plot.app q32 (Plot.app (Plot.asLegal q14 q19) q28) :); have q34 := (Plot.app q32
                                                                             (Plot.app (Plot.asLegal q18 q19) q27) :); have q35 := (Plot.app (@legal_hot _ qi1 b q19) (Plot.app (Plot.asLegal q5 q19) q30) :); have q36 := (Plot.app q35
                                                                             (Plot.app (Plot.asLegal q10 q19) q29) :); have q37 := (Plot.app q36 (Plot.app (Plot.asLegal q14 q19) q28) :); have q38 := (Plot.app (Plot.app (Plot.app
                                                                             (Plot.app q26 q33) q34) q37) (@Plot.app q19 _ _ q6 _ _ _ _ q36 _ (Plot.app (Plot.asLegal q18 q19) q27)) :); have q39 := (Plot.app (@legal_ry _ qi1 b q19) (Plot.app
                                                                             (Plot.asLegal q5 q19) q30) :); have q40 := (Plot.app q39 (Plot.app (Plot.asLegal q10 q19) q29) :); have q41 := (Plot.app q40 (Plot.app
                                                                             (Plot.asLegal q14 q19) q28) :); have q42 := (Plot.app (Plot.app q38 q41) (@Plot.app q19 _ _ q6 _ _ _ _ q40 _ (Plot.app (Plot.asLegal q18 q19) q27)) :);
                                                                             have q43 := (Plot.app (@Plates.legal_fly true z q19) (Plot.app (Plot.asLegal q5 q19) q30) :); have q44 := (Plot.app q43 (Plot.app (Plot.asLegal q10 q19) q29) :);
                                                                             have q45 := (Plot.app q44 (Plot.app (Plot.asLegal q14 q19) q28) :); have q46 := (Plot.app q45 (Plot.app (Plot.asLegal q18 q19) q27) :);
                                                                             have q47 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q19 :); have q50 := (fun (q48 : NSA.Obj.El q19.obj) => HB.b._proof_1
                                                                             (Slot.I (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 q48)))))) :); have q53 := (fun (q51 : NSA.Obj.El q19.obj) => Slot.I._proof_1 (q4 (ieval q8 (ieval q12
                                                                             (ieval q16 (ieval q20 q51))))) :); have q54 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q53 (@Transfer.Prog.plot_push q19 (PUnit.{1}) _ _ _ _ q47 (Plot.app
                                                                             (Plot.asLegal q5 q19) q30)) :); have q55 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _ (fun i => Slot.I (q4 (ieval q8 (ieval q12 (ieval q16
                                                                             (ieval q20 i)))))) q47 q54 :); have q56 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.b (q4 (ieval q8 (ieval q12 (ieval q16
                                                                             (ieval q20 i)))))) q47 (@Transfer.Prog.plot_read _ _ _ _ _ _ q50 q55) :); have q57 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ))
                                                                             (Params.slotCap q22) q19 :); have q59 := (Transfer.Prog.plot_readProp _ q58 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q56 q57) :); have q62 := (fun
                                                                             (q60 : NSA.Obj.El q19.obj) => @instInvHy._proof_1 ℝ Real.instInv (Slot.a (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 q60)))))) :); have q65 := (fun
                                                                             (q63 : NSA.Obj.El q19.obj) => HB.a._proof_1 (Slot.I (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 q63)))))) :); have q66 := (@Transfer.Prog.plot_push _ _
                                                                             (fun ρ => ℝ) _ _ (fun i => Slot.a (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 i)))))) q47 (@Transfer.Prog.plot_read _ _ _ _ _ _ q65 q55) :);
                                                                             have q67 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q47 (@Transfer.Prog.plot_read _ _ _ _ _ _ q62 q66) :); have q68 := (Transfer.Prog.plot_readProp _ q58
                                                                             (Transfer.Prog.plot_push _ (fun ρ => ℝ) q67 q57) :); have q71 := (fun (q69 : NSA.Obj.El q19.obj) => Slot.t._proof_1 (q4 (ieval q8 (ieval q12 (ieval q16
                                                                             (ieval q20 q69))))) :); have q72 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q71 (@Transfer.Prog.plot_push q19 (PUnit.{1}) _ _ _ _ q47 (Plot.app
                                                                             (Plot.asLegal q5 q19) q30)) :); have q73 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.t (q4 (ieval q8 (ieval q12 (ieval q16
                                                                             (ieval q20 i)))))) q47 q72 :); have q74 := (Transfer.Prog.plot_readProp _ q58 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q73 q57) :); have q75 := (Plot.app (Plot.app
                                                                             (legal_and q19) q59) (Plot.app (Plot.app (legal_and q19) q68) q74) :); have q76 := (@Plot.app _ _ _ _ _ _ _ _ (legal_and q19) (fun i => Params.Live q22 (q4
                                                                             (ieval q8 (ieval q12 (ieval q16 (ieval q20 i)))))) q75 :); have q78 := (@legal_auto _ _ _ q77 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2)
                                                                             (HFinset hPrimes) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty hPrimes) q24.primes) q19 :);
                                                                             have q79 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q78 (Plot.app (Plot.asLegal q10 q19) q29) :); have q80 := (Transfer.Prog.plot_readProp _ (fun ρ =>
                                                                             ρ.2 ∈ ρ.1.2) q79 :); have q81 := (@legal_abs ℝ Real.linearOrder Real.instAddGroup q19 :); have q85 := (fun (q82 : NSA.Obj.El q19.obj) =>
                                                                             @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hintCast (Mode.shift (q13 (ieval q16 (ieval q20 q82))))) q83 :); have q88 := (fun (q86 : NSA.Obj.El q19.obj) =>
                                                                             @hintCast._proof_1 ℝ Real.instIntCast (Mode.shift (q13 (ieval q16 (ieval q20 q86)))) :); have q91 := (fun (q89 : NSA.Obj.El q19.obj) => Mode.shift._proof_1 (q13
                                                                             (ieval q16 (ieval q20 q89))) :); have q92 := (Transfer.Prog.plot_push _ (fun ρ => Gauge) q47 (Plot.app (Plot.asLegal q14 q19) q28) :);
                                                                             have q93 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => Mode.shift (q13 (ieval q16 (ieval q20 i)))) q47
                                                                             (@Transfer.Prog.plot_read _ _ _ _ _ _ q91 q92) :); have q94 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => hintCast (Mode.shift (q13 (ieval q16
                                                                             (ieval q20 i))))) q47 (@Transfer.Prog.plot_read _ _ _ _ _ _ q88 q93) :); have q95 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) q83 q19 :);
                                                                             have q96 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q85 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q94 q95) :); have q97 := (@Plot.app _ _ _ _ _ _ _ _ q81 (fun i =>
                                                                             Params.load q22 (Mode.shift (q13 (ieval q16 (ieval q20 i))))) q96 :); have q98 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) (Params.ledge q22) q19 :);
                                                                             have q99 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q47 q97) q98 :); have q100 := (@Plot.app _ _ _ _ _ _ _ _
                                                                             (legal_and q19) (fun i => Params.Board q22 (q13 (ieval q16 (ieval q20 i)))) (Transfer.Prog.plot_readProp _ q58 q99) :); have q103 := (fun
                                                                             (q101 : NSA.Obj.El q19.obj) => @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hintCast (Mode.shift (q17 (ieval q20 q101)))) q83 :); have q106 := (fun
                                                                             (q104 : NSA.Obj.El q19.obj) => @hintCast._proof_1 ℝ Real.instIntCast (Mode.shift (q17 (ieval q20 q104))) :); have q108 := (fun (q107 : NSA.Obj.El q19.obj) =>
                                                                             Mode.shift._proof_1 (q17 (ieval q20 q107)) :); have q109 := (Transfer.Prog.plot_push _ (fun ρ => Gauge) q47 (Plot.app (Plot.asLegal q18 q19) q27) :);
                                                                             have q110 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => Mode.shift (q17 (ieval q20 i))) q47 (@Transfer.Prog.plot_read _ _ _ _ _ _ q108 q109) :);
                                                                             have q111 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => hintCast (Mode.shift (q17 (ieval q20 i)))) q47
                                                                             (@Transfer.Prog.plot_read _ _ _ _ _ _ q106 q110) :); have q112 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q103 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q111 q95) :);
                                                                             have q113 := (@Plot.app _ _ _ _ _ _ _ _ q81 (fun i => Params.load q22 (Mode.shift (q17 (ieval q20 i)))) q112 :); have q114 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                             ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q47 q113) q98 :); have q115 := (@Plot.app _ _ _ _ _ _ _ _ (legal_and q19) (fun i => Params.Board q22 (q17
                                                                             (ieval q20 i))) (Transfer.Prog.plot_readProp _ q58 q114) :); have q118 := (@legal_auto _ _ _ (@NSA.instAllLegalEl _) (Transfer.Prog.push
                                                                             ((_ : Sigma q116) × Type) q117 (Params.Passports q22) (Transfer.Prog.push (Sigma q116) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} q116
                                                                             (fixed StationField) Transfer.Prog.empty q22.k) q24.L) z.printing.permit) q19 :); have q119 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q118 (Plot.app
                                                                             (Plot.asLegal q5 q19) q30) :); have q120 := (Transfer.Prog.plot_push _ (fun ρ => Nat.Primes) q119 (Plot.app (Plot.asLegal q10 q19) q29) :);
                                                                             have q121 := (Transfer.Prog.plot_push _ (fun ρ => Gauge) q120 (Plot.app (Plot.asLegal q14 q19) q28) :); have q122 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                             Gauge) q121 (Plot.app (Plot.asLegal q18 q19) q27) :); have q124 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2)
                                                                             (Transfer.Prog.plot_push _ q123 q122 q23) :); have q125 := (@Plot.app _ _ _ _ _ _ _ _ q115 (fun i => Plates.Flies z (q4 (ieval q8 (ieval q12 (ieval q16
                                                                             (ieval q20 i))))) (q9 (ieval q12 (ieval q16 (ieval q20 i)))) (q13 (ieval q16 (ieval q20 i))) (q17 (ieval q20 i)) (q21 i)) q124 :); have q126 := (Plot.app (Plot.app
                                                                             (legal_and q19) q80) (Plot.app q100 q125) :); have q127 := (Plot.app (Plot.app q42 (Plot.app q46 q23)) (Plot.app q76 q126) :);
                                                                             have q157 : (∀ (q128 : NSA.Obj.El q19.obj), Params.Live q22 (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 q128))))) ∧ Settings.Has q24 (q9 (ieval q12 (ieval q16
                                                                               (ieval q20 q128)))) ∧ Params.Board q22 (q13 (ieval q16 (ieval q20 q128))) ∧ Params.Board q22 (q17 (ieval q20 q128)) ∧ Plates.Flies z (q4 (ieval q8 (ieval q12
                                                                               (ieval q16 (ieval q20 q128))))) (q9 (ieval q12 (ieval q16 (ieval q20 q128)))) (q13 (ieval q16 (ieval q20 q128))) (q17 (ieval q20 q128)) (q21 q128) → Preserves
                                                                               (ry b (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 q128))))) (q9 (ieval q12 (ieval q16 (ieval q20 q128)))) (q13 (ieval q16 (ieval q20 q128)))) (ry b (q4
                                                                               (ieval q8 (ieval q12 (ieval q16 (ieval q20 q128))))) (q9 (ieval q12 (ieval q16 (ieval q20 q128)))) (q17 (ieval q20 q128))) (Plates.fly z (q4 (ieval q8 (ieval q12
                                                                               (ieval q16 (ieval q20 q128))))) (q9 (ieval q12 (ieval q16 (ieval q20 q128)))) (q13 (ieval q16 (ieval q20 q128))) (q17 (ieval q20 q128)) (q21 q128))) := (fun
                                                                             (q128 : NSA.Obj.El q19.obj) => let q130 := (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 q128)))) :); let q131 := (q9 (ieval q12 (ieval q16 (ieval q20 q128))) :);
                                                                             let q132 := (q13 (ieval q16 (ieval q20 q128)) :); let q133 := (q17 (ieval q20 q128) :); let q146 := (ry b q130 q131 q132 :); let q147 := (ry b q130 q131 q133 :);
                                                                             let q148 := (Plates.fly z q130 q131 q132 q133 (q21 q128) :); have q154 := (fun (q134 : Params.Live q22 q130)
                                                                             (q135 : Settings.Has q24 q131 ∧ Params.Board q22 q132 ∧ Params.Board q22 q133 ∧ Plates.Flies z q130 q131 q132 q133 (q21 q128)) => have q152 := (fun
                                                                             (q136 : Settings.Has q24 q131) (q137 : Params.Board q22 q132 ∧ Params.Board q22 q133 ∧ Plates.Flies z q130 q131 q132 q133 (q21 q128)) => have q150 := (fun
                                                                             (q138 : Params.Board q22 q132) (q139 : Params.Board q22 q133 ∧ Plates.Flies z q130 q131 q132 q133 (q21 q128)) => have q145 := (fun (q140 : Params.Board q22 q133)
                                                                             (q141 : Plates.Flies z q130 q131 q132 q133 (q21 q128)) => have q142 := (@Sync.fly _ qi1 _ (@syncL z b) _ _ q134 q136 _ _ _ (@Plates.valid _ qi1 _ q138)
                                                                             (@Plates.valid _ qi1 _ q140) q141 :); have q143 := (@Sync.fly _ qi1 _ (@syncU z b) _ _ q134 q136 _ _ _ (@Plates.valid _ qi1 _ q138)
                                                                             (@Plates.valid _ qi1 _ q140) q141 :); (Preserves.between (@fy _ qi1 b _ _ q134 q136 q132) (@fy _ qi1 b _ _ q134 q136 q133) q142 q143 :) :); (@And.casesOn _ _
                                                                             (fun x => Preserves q146 q147 q148) q139 q145 :) :); (@And.casesOn _ _ (fun x => Preserves q146 q147 q148) q137 q150 :) :); (@And.casesOn _ _ (fun x =>
                                                                             Preserves q146 q147 q148) q135 q152 :) :); (fun
                                                                             (q129 : Params.Live q22 q130 ∧ Settings.Has q24 q131 ∧ Params.Board q22 q132 ∧ Params.Board q22 q133 ∧ Plates.Flies z q130 q131 q132 q133 (q21 q128)) =>
                                                                             @And.casesOn _ _ (fun x => Preserves q146 q147 q148) q129 q154 :) :); (@Plot.app _ _ _ _ _ _ _ _ q127 q157 (@plot_proof q19 _ q157) :) :); (@plot_fun q15 (fun i =>
                                                                             NSA.Obj.El (Params.localMat q22 (q9 (ieval q12 (ieval q16 i))))) (fun i x => Hom (hot b (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i)))
                                                                             (q13 (ieval q16 i))) (hot b (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i))) (q17 i))) q6 q25.zoneSpace (fun i => instLawElInternalSpaceDyn
                                                                             (Params.localMat q22 (q9 (ieval q12 (ieval q16 i))))) (fun i x => Hom.instLawZoneSpace) (fun i A => etch (ry b (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q9
                                                                             (ieval q12 (ieval q16 i))) (q13 (ieval q16 i))) (ry b (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i))) (q17 i)) (Plates.fly z (q4 (ieval q8
                                                                             (ieval q12 (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i))) (q13 (ieval q16 i)) (q17 i) A) (Params.Live q22 (q4 (ieval q8 (ieval q12
                                                                             (ieval q16 i)))) ∧ Settings.Has q24 (q9 (ieval q12 (ieval q16 i))) ∧ Params.Board q22 (q13 (ieval q16 i)) ∧ Params.Board q22 (q17 i) ∧ Plates.Flies z (q4 (ieval q8
                                                                             (ieval q12 (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i))) (q13 (ieval q16 i)) (q17 i) A) (q186 (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q9 (ieval q12
                                                                             (ieval q16 i))) (q13 (ieval q16 i)) (q17 i) A)) q159 :) :); (@plot_fun q11 (fun i => Mode) (fun i x => NSA.Obj.El (Params.localMat q22 (q9 (ieval q12 i))) → Hom
                                                                             (hot b (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i)) (hot b (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) x)) q6 q189 (fun i =>
                                                                             instLawElInternalSpaceDyn (fixed Gauge)) (fun i x => instLawForallHom) (fun i n A => etch (ry b (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i)) (ry b (q4
                                                                             (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) n) (Plates.fly z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i) n A) (Params.Live q22 (q4 (ieval q8
                                                                             (ieval q12 i))) ∧ Settings.Has q24 (q9 (ieval q12 i)) ∧ Params.Board q22 (q13 i) ∧ Params.Board q22 n ∧ Plates.Flies z (q4 (ieval q8 (ieval q12 i))) (q9
                                                                             (ieval q12 i)) (q13 i) n A) (q186 (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i) n A)) q188 :) :); (@plot_fun q7 (fun i => Mode) (fun i x =>
                                                                             (n : Mode) → NSA.Obj.El (Params.localMat q22 (q9 i)) → Hom (hot b (q4 (ieval q8 i)) (q9 i) x) (hot b (q4 (ieval q8 i)) (q9 i) n)) q6 q192 (fun i =>
                                                                             instLawElInternalSpaceDyn (fixed Gauge)) (fun i x => instLawForallHom) (fun i m n A => etch (ry b (q4 (ieval q8 i)) (q9 i) m) (ry b (q4 (ieval q8 i)) (q9 i) n)
                                                                             (Plates.fly z (q4 (ieval q8 i)) (q9 i) m n A) (Params.Live q22 (q4 (ieval q8 i)) ∧ Settings.Has q24
                                                                             (q9 i) ∧ Params.Board q22 m ∧ Params.Board q22 n ∧ Plates.Flies z (q4 (ieval q8 i)) (q9 i) m n A) (q186 (q4 (ieval q8 i)) (q9 i) m n A)) q191 :) :); (@plot_fun q2
                                                                             (fun i => HPrime) (fun i x => (m n : Mode) → NSA.Obj.El (Params.localMat q22 x) → Hom (hot b (q4 i) x m) (hot b (q4 i) x n)) q6 q195 (fun i =>
                                                                             instLawElInternalSpaceDyn hPrimes) (fun i x => instLawForallHom) (fun i p m n A => etch (ry b (q4 i) p m) (ry b (q4 i) p n) (Plates.fly z (q4 i) p m n A)
                                                                             (Params.Live q22 (q4 i) ∧ Settings.Has q24 p ∧ Params.Board q22 m ∧ Params.Board q22 n ∧ Plates.Flies z (q4 i) p m n A) (q186 (q4 i) p m n A)) q194 :) :);
                                                                             (@plot_fun q1 (fun i => Slot) (fun i x => (p : HPrime) → (m n : Mode) → NSA.Obj.El (Params.localMat q22 p) → Hom (hot b x p m) (hot b x p n)) q6
                                                                                (Space.hom q6 q195) (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun i s p m n A => etch (ry b s p m) (ry b s p n)
                                                                                (Plates.fly z s p m n A) (Params.Live q22 s ∧ Settings.Has q24 p ∧ Params.Board q22 m ∧ Params.Board q22 n ∧ Plates.Flies z s p m n A)
                                                                                (q186 s p m n A)) q197 :))

def etch_ey₂ (s p x) :=
  etch (b.rf₂ x p) (b.ry₂ s p) (z.ey₂ s p x)
    (z.Live s ∧ z.Has p ∧ z.Slim x) (by
      rintro ⟨hs, hp, hx⟩
      exact Preserves.between
        (b.ff₂ hx hp) (b.fy₂ hs hp)
        (b.syncL.ey₂ hs hp (z.slim_width hx))
        (b.syncU.ey₂ hs hp (z.slim_width hx)))

theorem legal_etch_ey₂ : Legal b.etch_ey₂ := by unfold etch_ey₂; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 =>
                                                           (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_etch J_2) (Plot.app (Plot.app (Sheets.legal_V₂ z.toSheets J_2) a_2 :) (Plot.app
                                                             (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.app (Plates.legal_Y₂ z J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app
                                                             (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                             (plot_id J_2) :) :) :) :) (Plot.app (Plot.app (Sheets.legal_V₂ (sheets b) J_2) a_2 :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                             (plot_id J_2) :) :) :) :) (Plot.app (Plot.app (legal_hot₂ b J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                             (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.app (legal_rf₂ b J_2) a_2 :) (Plot.app
                                                             (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.app (legal_ry₂ b J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app
                                                             (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                             (plot_id J_2) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plates.legal_ey₂ z J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                             (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) a_2 :) :) (Plot.app (Plot.app
                                                             (legal_and J_2) (Plot.app (Plot.app (legal_and J_2) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push
                                                             ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ =>
                                                             ℝ) (fun ρ => ρ.2.b) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band)
                                                             (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2)
                                                             (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :)))))) (legal_auto (Params.slotCap z.toParams) J_2))) :) (Plot.app (Plot.app (legal_and J_2)
                                                             (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                                                             (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2⁻¹)
                                                             (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read
                                                              ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.a) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read
                                                                ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_2) (Plot.app
                                                                (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                                (plot_id J_2) :) :) :)))))))) (legal_auto (Params.slotCap z.toParams) J_2))) :) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :)))) (legal_auto (Params.slotCap z.toParams) J_2))) :) :) :) (Plot.app (Plot.app (legal_and J_2) (Transfer.Prog.plot_readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × ρ.1.2) (fun ρ => ρ.2 ∈ ρ.1.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset hPrimes) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty hPrimes) z.primes) J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :))) :) (Plot.app (Params.legal_slim z.toParams J_2) a_2 :) :) :) :) (plot_proof fun i a => And.casesOn a fun hs right => And.casesOn right fun hp hx => Preserves.between (ff₂ b hx hp) (fy₂ b hs hp) (Sync.ey₂ b.syncL hs hp (Plates.slim_width z hx)) (Sync.ey₂ b.syncU hs hp (Plates.slim_width z hx))) :)

def etch_ver₂ (s p A) :=
  etch (b.ry₂ s p) (b.ry₂ s p) (z.ver₂ s p A)
    (z.Live s ∧ z.Has p ∧ z.OK A) (by
      rintro ⟨hs, hp, ho⟩
      exact Preserves.between
        (b.fy₂ hs hp) (b.fy₂ hs hp)
        (b.syncL.ver₂ hs hp ho)
        (b.syncU.ver₂ hs hp ho))

theorem legal_etch_ver₂ : Legal b.etch_ver₂ := by unfold etch_ver₂; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 =>
                                                             (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_etch J_2) (Plot.app (Plot.app (Plates.legal_Y₂ z J_2) (Plot.app
                                                               (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
                                                               (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.app (Plates.legal_Y₂ z J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                               (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.app
                                                               (legal_hot₂ b J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app
                                                               (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.app (legal_hot₂ b J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app
                                                               (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                               (plot_id J_2) :) :) :) :) (Plot.app (Plot.app (legal_ry₂ b J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                               (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.app (legal_ry₂ b J_2) (Plot.app
                                                               (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
                                                               (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plates.legal_ver₂ z J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2)
                                                               (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) a_2 :) :) (Plot.app
                                                               (Plot.app (legal_and J_2) (Plot.app (Plot.app (legal_and J_2) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push
                                                               ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band)
                                                               (fun ρ => ℝ) (fun ρ => ρ.2.b) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp)
                                                               (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app
                                                               (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :)))))) (legal_auto (Params.slotCap z.toParams) J_2))) :) (Plot.app (Plot.app (legal_and J_2)
                                                               (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ)
                                                                (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2)
                                                                  (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2⁻¹) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2)
                                                                  (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.a) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_2)
                                                                  (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
                                                                  (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :))))))))
                                                                  (legal_auto (Params.slotCap z.toParams) J_2))) :) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :)))) (legal_auto (Params.slotCap z.toParams) J_2))) :) :) :) (Plot.app (Plot.app (legal_and J_2) (Transfer.Prog.plot_readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × ρ.1.2) (fun ρ => ρ.2 ∈ ρ.1.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset hPrimes) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty hPrimes) z.primes) J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :))) :) (Transfer.Prog.plot_readProp ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (fun ρ => Integral ρ.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) z.L) z.L) J_2) a_2)) :) :) :) (plot_proof fun i a => And.casesOn a fun hs right => And.casesOn right fun hp ho => Preserves.between (fy₂ b hs hp) (fy₂ b hs hp) (Sync.ver₂ b.syncL hs hp ho) (Sync.ver₂ b.syncU hs hp ho)) :)

def etch_res₂ (s t p) :=
  etch (b.ry₂ s p) (b.ry₂ t p) (z.res₂ s t p)
    (z.Live s ∧ z.Has p ∧ t ≤ s) (by
      rintro ⟨hs, hp, ht⟩
      exact Preserves.between
        (b.fy₂ hs hp) (b.fy₂ (hs.mono ht) hp)
        ((b.syncL.res₂ hs hp ht).le)
        ((b.syncU.res₂ hs hp ht).le))

theorem legal_etch_res₂ : Legal b.etch_res₂ := by unfold etch_res₂; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 =>
                                                             (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_etch J_2) (Plot.app (Plot.app (Plates.legal_Y₂ z J_2) (Plot.app
                                                               (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) a_2 :) :) (Plot.app (Plot.app (Plates.legal_Y₂ z J_2)
                                                               (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) a_2 :) :) (Plot.app (Plot.app (legal_hot₂ b J_2) (Plot.app (Plot.asLegal a J_2)
                                                               (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) a_2 :) :) (Plot.app (Plot.app (legal_hot₂ b J_2) (Plot.app
                                                               (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) a_2 :) :) (Plot.app (Plot.app (legal_ry₂ b J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app
                                                               (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) a_2 :) :) (Plot.app (Plot.app (legal_ry₂ b J_2) (Plot.app (Plot.asLegal a_1 J_2)
                                                               (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) a_2 :) :) (Plot.app (Plot.app (Plot.app (Plates.legal_res₂ z J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app
                                                               (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                               (plot_id J_2) :) :) :) a_2 :) :) (Plot.app (Plot.app (legal_and J_2) (Plot.app (Plot.app (legal_and J_2) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ =>
                                                               ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2)
                                                               (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.b) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_2)
                                                               (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_2)
                                                               (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :)))))) (legal_auto
                                                               (Params.slotCap z.toParams) J_2))) :) (Plot.app (Plot.app (legal_and J_2) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2)
                                                               (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read
                                                               ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2⁻¹) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read
                                                               ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.a) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read
                                                               ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ =>
                                                                Stamp) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :)))))))) (legal_auto (Params.slotCap z.toParams) J_2))) :) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :)))) (legal_auto (Params.slotCap z.toParams) J_2))) :) :) :) (Plot.app (Plot.app (legal_and J_2) (Transfer.Prog.plot_readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × ρ.1.2) (fun ρ => ρ.2 ∈ ρ.1.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset hPrimes) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty hPrimes) z.primes) J_2) a_2)) :) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × Stamp) × Stamp) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Stamp) (fun ρ => Stamp) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :)) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :))) :) :) :) (plot_proof fun i a => And.casesOn a fun hs right => And.casesOn right fun hp ht => Preserves.between (fy₂ b hs hp) (fy₂ b (Params.Live.mono hs ht) hp) (Eq.le (Sync.res₂ b.syncL hs hp ht)) (Eq.le (Sync.res₂ b.syncU hs hp ht))) :)

def etch_cut (p x y) :=
  etch (b.rf x p) (b.rf y p) (z.cut p x y)
    (z.Has p ∧ z.Slim x ∧ z.Slim y ∧ Params.Near y x) (by
      rintro ⟨hp, hx, hy, hk⟩
      exact Preserves.between
        (b.ff hx hp) (b.ff hy hp)
        (b.syncL.cut hp (z.slim_width hy) (z.slim_width hx) (z.near hk)).le
        (b.syncU.cut hp (z.slim_width hy) (z.slim_width hx) (z.near hk)).le)

theorem legal_etch_cut : Legal b.etch_cut := by unfold etch_cut; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 =>
                                                           (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_etch J_2) (Plot.app (Plot.app (Sheets.legal_Vy z.toSheets J_2) (Plot.app
                                                             (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                             (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :) (Plot.app (Plot.app (Sheets.legal_Vy z.toSheets J_2) a_2 :) (Plot.app (Plot.asLegal a J_2) (Plot.app
                                                             (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :) (Plot.app (Plot.app (Sheets.legal_Vy (sheets b) J_2) (Plot.app (Plot.asLegal a_1 J_2)
                                                             (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                             (plot_id J_2) :) :) :) :) :) (Plot.app (Plot.app (Sheets.legal_Vy (sheets b) J_2) a_2 :) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                             (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :) (Plot.app (Plot.app (legal_rf b J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                             (plot_id J_2) :) :) :) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :) (Plot.app (Plot.app
                                                             (legal_rf b J_2) a_2 :) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :) (Plot.app (Plot.app
                                                             (Plot.app (Plates.legal_cut z J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app
                                                             (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) a_2 :) :) (Plot.app (Plot.app (legal_and J_2) (Transfer.Prog.plot_readProp
                                                             ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × ρ.1.2) (fun ρ => ρ.2 ∈ ρ.1.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) (legal_auto
                                                             (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset hPrimes) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                             (GermKit.U.standard Type) Transfer.Prog.empty hPrimes) z.primes) J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                             (plot_id J_2) :) :) :))) :) (Plot.app (Plot.app (legal_and J_2) (Plot.app (Params.legal_slim z.toParams J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                             (plot_id J_2) :) :) :) :) (Plot.app (Plot.app (legal_and J_2) (Plot.app (Params.legal_slim z.toParams J_2) a_2 :) :) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ)
                                                             (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) a_2)
                                                             (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ)
                                                              (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) (Plot.app
                                                                (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :)) (legal_auto
                                                                (Ej 30)⁻¹ J_2))))) :) :) :) :) (plot_proof fun i a => And.casesOn a fun hp right => And.casesOn right fun hx right => And.casesOn right fun hy hk => Preserves.between (ff b hx hp) (ff b hy hp) (Eq.le (Sync.cut b.syncL hp (Plates.slim_width z hy) (Plates.slim_width z hx) (Plates.near z hk))) (Eq.le (Sync.cut b.syncU hp (Plates.slim_width z hy) (Plates.slim_width z hx) (Plates.near z hk)))) :)

def etch_arc (p x a r) :=
  etch (b.rf x p) (b.rf x p) (z.arc p x a r)
    (z.Has p ∧ z.Slim x ∧ 0 < (a : ℝˢ)) (by
      rintro ⟨hp, hx, ha⟩
      exact Preserves.between
        (b.ff hx hp) (b.ff hx hp)
        (b.syncL.arc hp hx ha r)
        (b.syncU.arc hp hx ha r))

theorem legal_etch_arc : Legal b.etch_arc := by unfold etch_arc; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 =>
                                                           (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_etch J_3) (Plot.app (Plot.app (Sheets.legal_Vy z.toSheets J_3) (Plot.app
                                                             (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) (Plot.app (Plot.asLegal a J_3) (Plot.app
                                                             (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) :) (Plot.app (Plot.app
                                                             (Sheets.legal_Vy z.toSheets J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) (Plot.app
                                                             (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) :) (Plot.app
                                                             (Plot.app (Sheets.legal_Vy (sheets b) J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :)
                                                             (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) :)
                                                             (Plot.app (Plot.app (Sheets.legal_Vy (sheets b) J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                             (plot_id J_3) :) :) :) :) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                             (plot_id J_3) :) :) :) :) :) :) (Plot.app (Plot.app (legal_rf b J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                             (plot_id J_3) :) :) :) :) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                             (plot_id J_3) :) :) :) :) :) :) (Plot.app (Plot.app (legal_rf b J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                             (plot_id J_3) :) :) :) :) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                             (plot_id J_3) :) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_arc z J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                             (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                             (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) a_3 :) :) (Plot.app (Plot.app
                                                             (legal_and J_3) (Transfer.Prog.plot_readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × ρ.1.2) (fun ρ => ρ.2 ∈ ρ.1.2) (Transfer.Prog.plot_push
                                                              ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset hPrimes)
                                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty hPrimes) z.primes) J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app
                                                                (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                                (plot_id J_3) :) :) :) :))) :) (Plot.app (Plot.app (legal_and J_3) (Plot.app (Params.legal_slim z.toParams J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty 0) J_3) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :))) :) :) :) (plot_proof fun i a => And.casesOn a fun hp right => And.casesOn right fun hx ha => Preserves.between (ff b hx hp) (ff b hx hp) (Sync.arc b.syncL hp hx ha (x_3 i)) (Sync.arc b.syncU hp hx ha (x_3 i))) :)

def etch_lo (s t p) :=
  etch (b.ry s p .canon) (b.rl s t p) (z.lo s t p)
    (z.Wraps s t p) (by
      intro hw
      exact Preserves.between
        (b.fy hw.choose_spec.low hw.choose_spec.has .canon) (b.fl hw.choose_spec)
        (le_rfl)
        (le_rfl))

theorem legal_etch_lo : Legal b.etch_lo := by unfold etch_lo; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 =>
                                                (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_etch J_2) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z J_2) (Plot.app (Plot.asLegal a J_2)
                                                   (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) a_2 :) (legal_auto Mode.canon J_2) :) :) (Plot.app (Plot.app (Plot.app
                                                   (Plates.legal_Lens z J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2)
                                                   (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) a_2 :) :) (Plot.app (Plot.app (Plot.app (legal_hot b J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2)
                                                   (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) a_2 :) (legal_auto Mode.canon J_2) :) :) (Plot.app (Plot.app (Plot.app (legal_lens b J_2) (Plot.app (Plot.asLegal a J_2)
                                                   (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                   (plot_id J_2) :) :) :) a_2 :) :) (Plot.app (Plot.app (Plot.app (legal_ry b J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                   (plot_id J_2) :) :) :) :) a_2 :) (legal_auto Mode.canon J_2) :) :) (Plot.app (Plot.app (Plot.app (legal_rl b J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2)
                                                   (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) a_2 :) :) (Plot.app (Plot.app
                                                   (Plot.app (Plates.legal_lo z J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app
                                                   (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) a_2 :) :) (Plot.app (Plot.app (Plot.app (Params.legal_wraps z.toParams J_2) (Plot.app
                                                   (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
                                                   (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) a_2 :) :) (plot_proof fun i hw => Preserves.between (fy b (Params.Pairing.low (Exists.choose_spec hw)) (Params.Pairing.has
  (Exists.choose_spec hw)) Mode.canon) (fl b (Exists.choose_spec hw)) le_rfl le_rfl) :)

def etch_hi (s t p) :=
  etch (b.ry t p .canon) (b.rl s t p) (z.hi s t p)
    (z.Wraps s t p) (by
      intro hw
      exact Preserves.between
        (b.fy hw.choose_spec.high hw.choose_spec.has .canon) (b.fl hw.choose_spec)
        ((b.syncL.hi hw.choose_spec).le)
        ((b.syncU.hi hw.choose_spec).le))

theorem legal_etch_hi : Legal b.etch_hi := by unfold etch_hi; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 =>
                                                (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_etch J_2) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z J_2) (Plot.app (Plot.asLegal a_1 J_2)
                                                   (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) a_2 :) (legal_auto Mode.canon J_2) :) :) (Plot.app (Plot.app (Plot.app (Plates.legal_Lens z J_2) (Plot.app (Plot.asLegal a J_2)
                                                   (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                   (plot_id J_2) :) :) :) a_2 :) :) (Plot.app (Plot.app (Plot.app (legal_hot b J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) a_2 :)
                                                   (legal_auto Mode.canon J_2) :) :) (Plot.app (Plot.app (Plot.app (legal_lens b J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                   (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) a_2 :) :) (Plot.app (Plot.app (Plot.app (legal_ry b J_2) (Plot.app
                                                   (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) a_2 :) (legal_auto Mode.canon J_2) :) :) (Plot.app (Plot.app (Plot.app (legal_rl b J_2) (Plot.app
                                                   (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
                                                   (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) a_2 :) :) (Plot.app (Plot.app (Plot.app (Plates.legal_hi z J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2)
                                                   (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) a_2 :) :) (Plot.app (Plot.app
                                                   (Plot.app (Params.legal_wraps z.toParams J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app
                                                   (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) a_2 :) :) (plot_proof fun i hw => Preserves.between (fy b (Params.Pairing.high (Exists.choose_spec hw))
  (Params.Pairing.has (Exists.choose_spec hw)) Mode.canon) (fl b (Exists.choose_spec hw)) (Eq.le (Sync.hi b.syncL (Exists.choose_spec hw))) (Eq.le (Sync.hi b.syncU (Exists.choose_spec hw)))) :)

def etch_focus (s t r u p) :=
  etch (b.rl s t p) (b.rl r u p) (z.focus s t r u p)
    (z.Sight s t r u p) (by
      intro hsight
      exact Preserves.between
        (b.fl hsight.choose_spec.1) (b.fl hsight.choose_spec.2.2.2)
        (b.syncL.focus hsight)
        (b.syncU.focus hsight))

theorem legal_etch_focus : Legal b.etch_focus := by unfold etch_focus; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 =>
                                                               (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_etch J_4) (Plot.app (Plot.app (Plot.app (Plates.legal_Lens z J_4) (Plot.app
                                                                 (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                                 (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                                 (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) a_4 :) :) (Plot.app (Plot.app (Plot.app (Plates.legal_Lens z J_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app
                                                                 (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                                 (plot_id J_4) :) :) :) a_4 :) :) (Plot.app (Plot.app (Plot.app (legal_lens b J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
                                                                 (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_4)
                                                                 (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) a_4 :) :) (Plot.app (Plot.app
                                                                 (Plot.app (legal_lens b J_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) (Plot.app
                                                                 (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) a_4 :) :) (Plot.app (Plot.app (Plot.app (legal_rl b J_4) (Plot.app (Plot.asLegal a J_4)
                                                                 (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                                 (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                                 (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) a_4 :) :) (Plot.app (Plot.app (Plot.app (legal_rl b J_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app
                                                                 (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                                 (plot_id J_4) :) :) :) a_4 :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_focus z J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app
                                                                 (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :)
                                                                 (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :)
                                                                 (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) (Plot.app
                                                                  (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                                    (plot_id J_4) :) :) :) a_4 :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Params.legal_sight z.toParams J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) a_4 :) :) (plot_proof fun i hsight => Preserves.between (fl b (Exists.choose_spec hsight).left) (fl b (Exists.choose_spec hsight).right.right.right) (Sync.focus b.syncL hsight) (Sync.focus b.syncU hsight)) :)

def etch_beam (s t p A B) :=
  etch (b.rl s t p) (b.rl s t p) (z.beam s t p A B)
    (z.Shines s t p A B) (by
      intro hbeam
      exact Preserves.between
        (b.fl hbeam.choose_spec.1) (b.fl hbeam.choose_spec.1)
        (b.syncL.beam hbeam)
        (b.syncU.beam hbeam))

theorem legal_etch_beam : Legal b.etch_beam := by unfold etch_beam; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 =>
                                                             (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_etch J_4) (Plot.app (Plot.app (Plot.app (Plates.legal_Lens z J_4) (Plot.app
                                                               (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                               (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                               (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                               (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plates.legal_Lens z J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
                                                               (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_4)
                                                               (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4)
                                                               (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (legal_lens b J_4) (Plot.app
                                                               (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                               (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                               (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                               (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (legal_lens b J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
                                                               (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_4)
                                                               (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4)
                                                               (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (legal_rl b J_4) (Plot.app
                                                               (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                               (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                               (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4)
                                                                (Plot.app (legal_ieval_const r_3 J_4)
                                                                   (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (legal_rl b J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_beam z J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) a_4 :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Params.legal_shines z.toParams J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) a_4 :) :) (plot_proof fun i hbeam => Preserves.between (fl b (Exists.choose_spec hbeam).left) (fl b (Exists.choose_spec hbeam).left) (Sync.beam b.syncL hbeam) (Sync.beam b.syncU hbeam)) :)

end Span

end OAI.NumberTheory.RankCircuits.Square
