-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Headset
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Dyestuff

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  FQ.Input.many Performance.padWire Performance.rawWire snapshot
  Program.script Scenery.theater
namespace Run
variable (z : Run)

def loud := z.master * z.n

open Real in
lemma loud_fits [z.toPlayhouse.OffBook] {w : ℝˢ} (small : w ≤ 6 * z.loud) :
    (@Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × ℝ) × Production) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × Production) => @LT.lt ℝ _ (@HMul.hMul ℝ ℝ ℝ _ (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ (by
        (set_option backward.isDefEq.respectTransparency false in
         exact @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0))))) (rexp (delta% (delta% ρ.1).2))) (@HPow.hPow ℝ ℕ ℝ _ (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ (by
        (set_option backward.isDefEq.respectTransparency false in
         exact @Nat.instAtLeastTwoHAddOfNat _
           (@Nat.instNeZeroSucc 0))))) (delta% ρ.2).dial.k)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty w) (delta% z.toPlayhouse.1))) := by
  have l : w + 2 ≤ z.widthTape * z.n := by (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1
                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                            let q3 := z.toPlayhouse
                                            let q4 := Playhouse.widthTape q3
                                            let q5 : (Hy ℝ) := hnatCast (Playhouse.n q3)
                                            let q6 := q4 * q5
                                            have q7 := @instIsStrictOrderedRingHy _ _ _ instIsStrictOrderedRing
                                            let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                            let q9 : (Hy ℝ) := hnatCast StageSize.rolls
                                            let q10 := Tropic.Op.inv q8 2
                                            have q11 := Tropic.Op.flipMul q8 q9 q10 (q9 / 2) (Tropic.Op.divRow q8 q9 2)
                                            have q12 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
                                            let q13 := Tropic.Op.sub q8 q4 q9
                                            have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
                                            let q15 := Playhouse.master q3 * q5
                                            let q16 := (Playhouse.high q3).toSettings
                                            let q17 := Q 500000000
                                            let q18 := q16.bar
                                            let q19 : (Tropic.Basis q8) := { base := 39, env := Tropic.fork q8 14 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9 / 2) (Tropic.fork q8 1 (fun h => q9) fun h =>
                                                                               Tropic.Op.sub q8 (q9 / 2) q4)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q4) fun h => q13) (Tropic.fork q8 5 (fun h => 2) fun h => Tropic.Step.one q8)))
                                                                               (Tropic.fork q8 10 (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => w) fun h => w + 2) (Tropic.fork q8 9 (fun h => Tropic.Op.sub q8 (w + 2) q6) fun h => q6))
                                                                               (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q10) fun h => 6 * loud z) (Tropic.fork q8 13 (fun h => q15) fun h => Tropic.Op.sub q8 w (6 * loud z)))))
                                                                               (Tropic.fork q8 21 (Tropic.fork q8 17 (Tropic.fork q8 15 (fun h => hnatCast q16.T ^ 4) (Tropic.fork q8 16 (fun h => q5) fun h => hnatCast q16.T))
                                              (Tropic.fork q8 19 (Tropic.fork q8 18 (fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1)) fun h => q17) (Tropic.fork q8 20 (fun h => Tropic.Op.sub q8 q9 q17) fun h => Tropic.Op.sub q8
                                              (Scale.v ⊥) 2))) (Tropic.fork q8 25 (Tropic.fork q8 23 (Tropic.fork q8 22 (fun h => Scale.v ⊥) fun h => Tropic.Op.sub q8 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))
                                              (Tropic.fork q8 24 (fun h => q18) fun h => Playhouse.bar q3 ^ 2)) (Tropic.fork q8 27 (Tropic.fork q8 26 (fun h => Tropic.Step.cost q8 (Scale.v StageSize.R)) fun h => Scale.v StageSize.R)
                                              (Tropic.fork q8 28 (fun h => Scale.v q16.h) fun h => Tropic.Op.sub q8 q18 (Scale.v StageSize.R))))) }
                                            have q20 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q19 0 (q9 / 2) 39 rfl rfl) _ _ (Tropic.spot_intro q8 q19 1 q9 39 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q11 q12)
                                            have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q19 4 q13 39 rfl rfl) _ _ (Tropic.spot_intro q8 q19 1 q9 39 rfl rfl) _ _ (Tropic.spot_intro q8 q19 3 q4 39 rfl rfl)
                                              (Tropic.Op.subRow q8 q4 q9)
                                            have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q8 q19 _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 2 _ 39 rfl rfl) q4 _ (@Tropic.spot_intro q8 q19 3 q4 39 rfl rfl) _ _
                                              (Tropic.spot_intro q8 q19 0 (q9 / 2) 39 rfl rfl) (@Tropic.Op.subRow q8 _ q4)) 2) _ q21
                                            have q23 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q22)
                                            have q24 := Tropic.spot_intro q8 q19 2 (Tropic.Op.sub q8 (q9 / 2) q4) 39 rfl rfl
                                            have q25 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (q9 / 2) q4)) (Tropic.Op.leSub q8 (q9 / 2) q4) (@And.left _ _ (@Playhouse.tape q3 qi1))
                                            have q26 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q24 q25) 2
                                            have q27 := @Iff.mp _ (Tropic.Good q8 true true q13) (Tropic.Op.leSub q8 q4 q9) (@And.right _ _ (@Playhouse.tape q3 qi1))
                                            have q28 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q8 q19 4 q13 39 rfl rfl) q27
                                            have q29 := Tropic.Lin.plus _ _ _ _ _ q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))) q28
                                            let q32 := Tropic.Step.two q8
                                            have q34 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))) (@Tropic.Lin.ofGood q8 q19 _ q13 _ _ _ q24 q25) 2
                                            have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q19 _ q21) _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 20 _ 39 rfl rfl) q17 _
                                              (Tropic.spot_intro q8 q19 19 q17 39 rfl rfl) q9 _ (Tropic.spot_intro q8 q19 1 q9 39 rfl rfl) (@Tropic.Op.subRow q8 q9 q17)))
                                            have q42 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 500000000 rfl
                                            have q43 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 400000000) q17 (Tropic.Step.one q8)) (@Iff.refl _) (Q_gap q42)
                                            let q45 := Scale.v q16.sharp
                                            have q46 := @Iff.mp _ (¬Tropic.Cmp q8 q45 q5 (hnatCast q16.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q16))
                                            have q49 := fun (q47 : ¬Tropic.Good q8 true false q5) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast q16.n) 0) (¬Tropic.Good q8 true true q5) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q5) (@And.left _ _
                                              (@Settings.on_n q16)) (Tropic.Step.sign_cover _ _ q47)
                                            have q52 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q19 7 w 39 rfl rfl) _ _ (Tropic.spot_intro q8 q19 5 2 39 rfl rfl) _ _ (Tropic.spot_intro q8 q19 8 (w + 2) 39 rfl rfl) rfl
                                            have q53 := Tropic.Lin.rzPlus _ _ _ q52 _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 9 _ 39 rfl rfl) q6 _ (Tropic.spot_intro q8 q19 10 q6 39 rfl rfl) _ _
                                              (Tropic.spot_intro q8 q19 8 (w + 2) 39 rfl rfl) (@Tropic.Op.subRow q8 _ q6)))
                                            have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.rscale q8 q19 _ _ (@Tropic.spot_intro q8 q19 5 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q8 q19 6 _ 39 rfl rfl) 1 2
                                              (Tropic.Op.castRow q8 2))) _ q53
                                            have q55 := Tropic.spot_intro q8 q19 12 (6 * loud z) 39 rfl rfl
                                            have q56 := Tropic.Op.scaleMul q8 6 q15 (6 * loud z) 1 6 rfl (Tropic.Op.castRow q8 6)
                                            have q57 := Tropic.Lin.rscale _ _ _ _ q55 _ _ (Tropic.spot_intro q8 q19 13 q15 39 rfl rfl) _ _ q56
                                            have q58 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q57) _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 14 _ 39 rfl rfl) _ _ q55 w _ (Tropic.spot_intro q8 q19 7 w 39 rfl rfl)
                                              (@Tropic.Op.subRow q8 w _))
                                            have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q8 q19 _ (@Tropic.Lin.rscale q8 q19 q10 _ (@Tropic.spot_intro q8 q19 11 q10 39 rfl rfl) _ _
                                              (@Tropic.spot_intro q8 q19 6 _ 39 rfl rfl) 2 1 q12) 2) _ q58
                                            have q60 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q54 _ q59)
                                            have q68 := @Iff.mp _ (¬Tropic.Cmp q8 q45 (hnatCast q16.T) (Tropic.Step.one q8)) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q16))
                                            have q70 := fun (q67 : (Tropic.Good q8 false false (hnatCast q16.T ^ 4) :)) => have q69 := (@Iff.mp (Tropic.Good q8 false false (hnatCast q16.T ^ 4) :) (Tropic.Good q8 false false
                                              (hnatCast q16.T)) (@Tropic.Step.pow_zero_link q8 _ _ 3 rfl) q67 :); (Tropic.Step.cmp_z _ _ _ _ q68 q69 :)
                                            have q71 := Tropic.spot_intro q8 q19 6 (Tropic.Step.one q8) 39 rfl rfl
                                            have q72 := Tropic.Mag.ofUnit _ _ q45 _ (Tropic.Mag.ofOne _ _ _ q71)
                                            have q75 := Tropic.Mag.ofUnit _ _ q45 _ (@Tropic.Mag.negUnit q8 q19 _ (@Tropic.Mag.ofPow q8 q19 _ _ (@Tropic.spot_intro q8 q19 17 _ 39 rfl rfl) _ _
                                              (@Tropic.spot_intro q8 q19 15 _ 39 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q8 q45 _ _ q68)))
                                            have q76 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
                                            have q77 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 300000000) (Q 400000000) (Tropic.Step.one q8)) (@Iff.refl _) (Q_gap q76)
                                            have q78 := Tropic.Step.cmp_link q8 (Scale.v q16.h) (Q 400000000) (Tropic.Step.one q8) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q77)
                                            have q79 := Tropic.Mag.strong _ _ q45 _ _ _ q71 _ _ (@Tropic.spot_intro q8 q19 17 _ 39 rfl rfl) q68 q78
                                            have q80 := Tropic.Mag.plus _ _ _ _ q75 _ (Tropic.Mag.times _ _ _ _ q79 4)
                                            have q81 := Tropic.spot_intro q8 q19 18 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 39 rfl rfl
                                            have q83 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q19 5 2 39 rfl rfl) _ _ q71 _ _ (Tropic.Op.castRow q8 2)
                                            have q84 := Tropic.Lin.rzPlus _ _ _ q83 _ (@Tropic.Lin.rzTimes q8 q19 _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.rscale q8 q19 q10 _
                                              (Tropic.spot_intro q8 q19 11 q10 39 rfl rfl) _ _ q71 2 1 q12)) 2)
                                            have q85 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 21 _ 39 rfl rfl) _ _ (Tropic.spot_intro q8 q19 5 2 39 rfl rfl) _ _
                                              (@Tropic.spot_intro q8 q19 22 _ 39 rfl rfl) (@Tropic.Op.subRow q8 _ _))) _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 23 _ 39 rfl rfl) _ _ q81 _ _
                                              (@Tropic.spot_intro q8 q19 22 _ 39 rfl rfl) (@Tropic.Op.subRow q8 _ _))
                                            have q86 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q84 _ q85)
                                            have q87 := Tropic.spot_intro q8 q19 21 (Tropic.Op.sub q8 (Scale.v ⊥) 2) 39 rfl rfl
                                            have q88 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 _ _) Scale.v_bot)
                                            have q89 := Tropic.Lin.plus _ _ _ _ _ q86 (Tropic.Pack.spot (Nat.pow 39 21)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q87 q88)
                                            have q90 := Tropic.spot_intro q8 q19 23 (Tropic.Op.sub q8 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 39 rfl rfl
                                            have q91 := Tropic.Op.eqSub q8 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
                                            have q92 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q91 rfl
                                            have q93 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q90 (Tropic.Step.of_zero _ _ true q92)
                                            have q96 := fun (q82 : ¬Tropic.Promo q8 true q10 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18)))
                                              (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q81 q82) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 23))) q93 :);
                                              (Tropic.Lin.finish q8 q19 true q10 true (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.spot_intro q8 q19 11 q10 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 6)) 2))) (Tropic.Pack.times (Tropic.Pack.swap
                                                 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 11)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 6)) 1)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 21)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 22))))) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 23)) (Tropic.Pack.spot (Nat.pow 39 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 22)))))) (Tropic.Pack.spot (Nat.pow 39 21)))
                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 23))))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q94) 3
                                                 (@Tropic.checked q8 q19 _ 39 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q12) :)
                                            have q97 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q96)
                                            have q100 := fun (q98 : Tropic.Good q8 false false q10) => Tropic.Op.scalePos _ _ _ _ q12 (Tropic.Step.of_zero _ _ true q98)
                                            have q101 := Tropic.Mag.weak _ _ _ q32 _ _ q81 _ _ q71 (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q32 _ _ q97 q100) (Tropic.Mag.twoMark q8 q45)
                                            have q102 := Tropic.Mag.strong _ _ q45 _ _ _ q71 _ _ (Tropic.spot_intro q8 q19 19 q17 39 rfl rfl) q43 q78
                                            have q103 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q8 q19 11 q10 39 rfl rfl) _ _ q81 q97 q100 (Tropic.Mag.twoMark q8 q45)
                                            let q112 := Tropic.Mag.join q8 (Q 400000000) (Scale.v StageSize.R)
                                            have q115 := Tropic.spot_intro q8 q19 25 (Playhouse.bar q3 ^ 2 :) 39 rfl rfl
                                            have q116 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q16.u) q18 (Tropic.Step.one q8)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q16))
                                            have q117 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q8 q19 24 q18 39 rfl rfl) _ _ q115 _ rfl (Tropic.Step.cmp_z _ _ _ _ q116)
                                            have q120 := fun (q118 : (Tropic.Good q8 false false (Playhouse.bar q3 ^ 2) :)) => Tropic.Step.cmp_z _ _ _ _ q116 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q18 _ 1 rfl) q118)
                                            have q121 := Tropic.Step.prod_nz q8 (Playhouse.bar q3 ^ 2 :) q5 q15 rfl q120 (Tropic.Step.cmp_z _ _ _ _ q46)
                                            have q122 := Tropic.Mag.ofMul _ _ _ _ q115 _ _ (Tropic.spot_intro q8 q19 16 q5 39 rfl rfl) _ _ (Tropic.spot_intro q8 q19 13 q15 39 rfl rfl) rfl q121
                                            have q123 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q112 _ q117) _ (Tropic.Mag.ofUnit _ _ q112 _ q122)
                                            have q124 := Tropic.spot_intro q8 q19 26 (Tropic.Step.cost q8 (Scale.v StageSize.R)) 39 rfl rfl
                                            have q125 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q112)
                                            have q126 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q124 q125) 2
                                            have q127 := Tropic.spot_intro q8 q19 27 (Scale.v StageSize.R) 39 rfl rfl
                                            have q129 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q18 _) (@And.left _ _ (@Playhouse.facts q3)))
                                            have q130 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q8 q19 29 _ 39 rfl rfl) q129
                                            have q133 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q16)))
                                            have q134 := @Iff.mp (0 < q18) (¬Tropic.Good q8 true true q18) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q18) q133
                                            have q136 := fun (q128 : ¬Tropic.Promo q8 true q18 (Scale.v StageSize.R)) => have q131 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 27)))
                                              (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q127 q128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 29))) q130 :); have q132 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q19 _ q18 _
                                              (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 29 _ 39 rfl rfl) _ _ q127 q18 _ (Tropic.spot_intro q8 q19 24 q18 39 rfl rfl) (@Tropic.Op.subRow q8 q18 _))) _ q131 :);
                                              (Tropic.Lin.finish q8 q19 true q18 true (Tropic.Pack.spot (Nat.pow 39 24)) (Tropic.spot_intro q8 q19 24 q18 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 39 29)) (Tropic.Pack.spot (Nat.pow 39 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 24)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 27)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 29))))) q132 0 (@Tropic.checked q8 q19 _ 39 rfl rfl) q134 :)
                                            have q137 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q136)
                                            have q138 := Tropic.Step.cmp_link _ q32 _ _ q137 (Tropic.Step.cmp_z _ _ _ _ q116)
                                            have q139 := Tropic.Mag.weak _ _ _ q32 _ _ q127 _ _ q124 (Tropic.Step.cost_lb q8 (Scale.v StageSize.R)) q138 (Tropic.Mag.twoMark q8 q112)
                                            have q140 := Tropic.Mag.plus _ _ _ _ q126 _ (Tropic.Mag.times _ _ _ _ q139 2)
                                            have q144 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v StageSize.R) (Scale.v q16.h) (Tropic.Step.one q8)) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q16))
                                            have q145 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q112)
                                            have q146 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 q19 28 _ 39 rfl rfl) _ _ q71 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q144) q145
                                            have q147 := Tropic.Mag.forceOut _ _ _ _ _ _ q71 _ _ (@Tropic.spot_intro q8 q19 28 _ 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q16))) q78 _ q146
                                              (@Tropic.checked q8 q19 _ 39 rfl rfl)
                                            have q152 := Tropic.spot_intro q8 q19 14 (Tropic.Op.sub q8 w (6 * loud z)) 39 rfl rfl
                                            have q153 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 w (6 * loud z))) (Tropic.Op.leSub q8 w (6 * loud z)) small
                                            have q166 := Tropic.spot_intro q8 q19 20 (Tropic.Op.sub q8 q9 q17) 39 rfl rfl
                                            have q167 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q9 q17) (@QN_cast _))
                                            have q191 := Tropic.Mag.ofUnit _ _ q112 _ (Tropic.Mag.ofOne _ _ _ q71)
                                            have q209 := Tropic.checked q8 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 0)) 2) (Tropic.Pack.swap
                                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot
                                              (Nat.pow 39 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.spot (Nat.pow 39 1)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 39 4))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 3)) 1))) 39 rfl rfl
                                            have q211 := fun (q1 : ¬w + 2 ≤ q6) => have q63 := (fun (q61 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 (w + 2) q6)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q8 _ q6)
                                              (@Tropic.Step.sign_cover q8 _ q61)) :); have q64 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q8 q19 9 _ 39 rfl rfl) (Classical.byContradiction q63) :);
                                              have q65 := (Tropic.Lin.plus _ _ _ _ _ q60 (Tropic.Pack.spot (Nat.pow 39 9)) q64 :); have q162 := (fun (q40 : Tropic.Promo q8 true q17 q4) => have q44 := (Tropic.Step.cmp_link _ q32 _ _
                                              (Tropic.Step.promo_cmp _ _ _ _ q40) (Tropic.Step.cmp_z _ _ _ _ q43) :); have q73 := (Tropic.Mag.ofUnit _ _ q45 _ (@Tropic.Mag.negUnit q8 q19 _ (@Tropic.Mag.ofMul q8 q19 q4 _
                                              (Tropic.spot_intro q8 q19 3 q4 39 rfl rfl) q5 _ (Tropic.spot_intro q8 q19 16 q5 39 rfl rfl) q6 _ (Tropic.spot_intro q8 q19 10 q6 39 rfl rfl) rfl (@Tropic.Step.prod_nz q8 q4 q5 q6 rfl q44
                                              (Tropic.Step.cmp_z _ _ _ _ q46)))) :); have q74 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q72 4) _ q73 :); have q108 := (fun (q66 : Tropic.Cmp q8 q32 q6 q10) =>
                                              have q104 := (Tropic.Mag.plus _ _ _ _ q103 _ (@Tropic.Mag.plus q8 q19 q45 _ (@Tropic.Mag.weak q8 q19 q45 q32 q17 _ (Tropic.spot_intro q8 q19 19 q17 39 rfl rfl) q4 _
                                              (Tropic.spot_intro q8 q19 3 q4 39 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q40) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q8 q45)) _ (@Tropic.Mag.weak q8 q19 q45 q32 q6 _
                                              (Tropic.spot_intro q8 q19 10 q6 39 rfl rfl) q10 _ (Tropic.spot_intro q8 q19 11 q10 39 rfl rfl) q66 (@Tropic.Step.prod_nz q8 q4 q5 q6 rfl q44 (Tropic.Step.cmp_z _ _ _ _ q46))
                                              (Tropic.Mag.twoMark q8 q45))) :); have q105 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q101 _ q102) _ q104 :); have q106 := (Tropic.Mag.plus _ _ _ _
                                              (Tropic.Mag.plus _ _ _ _ q74 _ q80) _ q105 :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 q19 15 _ 39 rfl rfl) _ _
                                              (Tropic.spot_intro q8 q19 16 q5 39 rfl rfl) q46 q70 _ q106 (@Tropic.checked q8 q19 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q107 :) :); have q109 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                              (Tropic.spot_intro q8 q19 11 q10 39 rfl rfl) q108 :); have q110 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) q109 4 :);
                                              have q113 := (Tropic.Mag.ofUnit _ _ q112 _ (@Tropic.Mag.negUnit q8 q19 _ (@Tropic.Mag.ofMul q8 q19 q4 _ (Tropic.spot_intro q8 q19 3 q4 39 rfl rfl) q5 _
                                              (Tropic.spot_intro q8 q19 16 q5 39 rfl rfl) q6 _ (Tropic.spot_intro q8 q19 10 q6 39 rfl rfl) rfl (@Tropic.Step.prod_nz q8 q4 q5 q6 rfl q44 (Tropic.Step.cmp_z _ _ _ _ q46)))) :);
                                              have q114 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q19 _ _ (Tropic.Mag.ofOne _ _ _ q71)) _ q113 :); have q149 := (fun (q111 : Tropic.Cmp q8 q32 q6 q15) =>
                                              have q141 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q19 q112 _ (@Tropic.Mag.weak q8 q19 q112 q32 q18 _ (Tropic.spot_intro q8 q19 24 q18 39 rfl rfl) _ _ q127 q137
                                              (Tropic.Step.cmp_z _ _ _ _ q116) (Tropic.Mag.twoMark q8 q112)) 2) _ (@Tropic.Mag.plus q8 q19 q112 _ (@Tropic.Mag.weak q8 q19 q112 q32 q17 _ (Tropic.spot_intro q8 q19 19 q17 39 rfl rfl) q4 _
                                              (Tropic.spot_intro q8 q19 3 q4 39 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q40) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q8 q112)) _ (@Tropic.Mag.weak q8 q19 q112 q32 q6 _
                                              (Tropic.spot_intro q8 q19 10 q6 39 rfl rfl) q15 _ (Tropic.spot_intro q8 q19 13 q15 39 rfl rfl) q111 (@Tropic.Step.prod_nz q8 q4 q5 q6 rfl q44 (Tropic.Step.cmp_z _ _ _ _ q46))
                                              (Tropic.Mag.twoMark q8 q112))) :); have q142 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q114 _ q123) _ (Tropic.Mag.plus _ _ _ _ q140 _ q141) :);
                                              have q143 := (Tropic.Mag.forceOut _ _ _ _ _ _ q71 _ _ (Tropic.spot_intro q8 q19 19 q17 39 rfl rfl) q43 q78 _ q142 (@Tropic.checked q8 q19 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _
                                              (Tropic.Mag.joinOut _ _ _ _ q143 q147) :) :); have q150 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q19 13 q15 39 rfl rfl) q149 :); have q151 := (Tropic.Lin.times _ _ _ _
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))) q150 6 :); have q154 := (Tropic.Lin.plus _ _ _ _ _ q151 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 14)))
                                              (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q152 q153) :); have q155 := (Tropic.Lin.plus _ _ _ _ _ q65 _ (Tropic.Lin.plus _ _ _ _ _ q110 _ q154) :); have q157 := (fun
                                              (q51 : ¬Tropic.Good q8 true true q6) => Tropic.Lin.finish q8 q19 true q6 true (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.spot_intro q8 q19 10 q6 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                              (Nat.pow 39 6)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 39 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 39 8))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 11)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                              (Nat.pow 39 6)) 1))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                              (Nat.pow 39 13)) 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))))))
                                              (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 39 13))) 6) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 14)))))) q155 0 (@Tropic.checked q8 q19 _ 39 rfl rfl) q51 :); have q160 := (fun
                                              (q41 : Tropic.Good q8 true false q4) => have q50 := (Tropic.Step.prod_sign q8 q4 q5 q6 rfl false false q41 (Classical.byContradiction q49) :); have q158 := (Tropic.Step.sign_zero _ _ q50
                                              (Classical.byContradiction q157) :); (Tropic.Step.prod_nz q8 q4 q5 q6 rfl q44 (Tropic.Step.cmp_z _ _ _ _ q46) q158 :) :); (Tropic.Step.promo_sign _ _ _ _ q40
                                              (Tropic.Step.sign_cover _ _ q160) :) :); have q163 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q19 3 q4 39 rfl rfl) q162 :); have q164 := (Tropic.Lin.plus _ _ _ _ _
                                              (Tropic.Lin.ofZero _ _ true q17 _ q39) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3))) q163 :); have q170 := (fun (q38 : ¬Tropic.Cmp q8 q32 q17 q13) =>
                                              have q165 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q8 q19 4 q13 39 rfl rfl) q38 :); have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 4)) q165
                                              (Tropic.Pack.spot (Nat.pow 39 20)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q166 q167) :); (Tropic.Lin.finish q8 q19 true q17 true (Tropic.Pack.spot (Nat.pow 39 19))
                                              (Tropic.spot_intro q8 q19 19 q17 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4))
                                              (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 20))
                                              (Tropic.Pack.spot (Nat.pow 39 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 39 4)) (Tropic.Pack.spot (Nat.pow 39 20)))) (Tropic.Lin.plus _ _ _ _ _ q164 _ q168) 0 (@Tropic.checked q8 q19 _ 39 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 _ q17) (@And.left _ _
                                              (@Q_large _))) :) :); have q172 := (fun (q37 : Tropic.Good q8 true false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q170) (Tropic.Step.cmp_z _ _ _ _ q43)
                                              (Tropic.Step.sign_zero _ _ q37 q27) :); have q174 := (fun (q31 : ¬Tropic.Cmp q8 q32 q13 q4) => have q33 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                              (Tropic.spot_intro q8 q19 3 q4 39 rfl rfl) q31 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3))) q33 _ q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _
                                              (@Tropic.Lin.ofZero q8 q19 _ q13 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q22)) _ q35 :); (Tropic.Lin.finish q8 q19 true q13 false (Tropic.Pack.spot (Nat.pow 39 4))
                                              (Tropic.spot_intro q8 q19 4 q13 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 0)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                              (Tropic.Pack.spot (Nat.pow 39 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 3)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 39 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))) 2))) q36 0
                                              (@Tropic.checked q8 q19 _ 39 rfl rfl) q172 :) :); have q175 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q170) (Tropic.Step.cmp_z _ _ _ _ q43) :);
                                              have q176 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q174) q175 :); have q180 := (Tropic.Mag.ofUnit _ _ q45 _ (@Tropic.Mag.negUnit q8 q19 _ (@Tropic.Mag.ofMul q8 q19 q4 _
                                              (Tropic.spot_intro q8 q19 3 q4 39 rfl rfl) q5 _ (Tropic.spot_intro q8 q19 16 q5 39 rfl rfl) q6 _ (Tropic.spot_intro q8 q19 10 q6 39 rfl rfl) rfl (@Tropic.Step.prod_nz q8 q4 q5 q6 rfl q176
                                              (Tropic.Step.cmp_z _ _ _ _ q46)))) :); have q181 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q72 4) _ q180 :); have q182 := (Tropic.Mag.plus _ _ _ _ q181 _
                                              (@Tropic.Mag.plus q8 q19 q45 _ q75 _ (@Tropic.Mag.plus q8 q19 q45 _ (Tropic.Mag.times _ _ _ _ q79 4) _ q101)) :); have q183 := (Tropic.Mag.weak _ _ _ _ _ _
                                              (Tropic.spot_intro q8 q19 19 q17 39 rfl rfl) _ _ (Tropic.spot_intro q8 q19 4 q13 39 rfl rfl) (Classical.byContradiction q170) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q8 q45) :);
                                              have q187 := (fun (q179 : Tropic.Cmp q8 q32 q6 q10) => have q184 := (Tropic.Mag.plus _ _ _ _ q183 _ (@Tropic.Mag.plus q8 q19 q45 _ (@Tropic.Mag.weak q8 q19 q45 q32 q6 _
                                              (Tropic.spot_intro q8 q19 10 q6 39 rfl rfl) q10 _ (Tropic.spot_intro q8 q19 11 q10 39 rfl rfl) q179 (@Tropic.Step.prod_nz q8 q4 q5 q6 rfl q176 (Tropic.Step.cmp_z _ _ _ _ q46))
                                              (Tropic.Mag.twoMark q8 q45)) _ (@Tropic.Mag.weak q8 q19 q45 q32 q13 _ (Tropic.spot_intro q8 q19 4 q13 39 rfl rfl) q4 _ (Tropic.spot_intro q8 q19 3 q4 39 rfl rfl)
                                              (Classical.byContradiction q174) q175 (Tropic.Mag.twoMark q8 q45))) :); have q185 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q19 q45 _ q102 _ q103) _ q184 :);
                                              have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 q19 15 _ 39 rfl rfl) _ _ (Tropic.spot_intro q8 q19 16 q5 39 rfl rfl) q46 q70 _ (Tropic.Mag.plus _ _ _ _ q182 _ q185)
                                              (@Tropic.checked q8 q19 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q186 :) :); have q188 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q19 11 q10 39 rfl rfl) q187 :);
                                              have q189 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) q188 4 :); have q192 := (Tropic.Mag.ofUnit _ _ q112 _ (@Tropic.Mag.negUnit q8 q19 _
                                              (@Tropic.Mag.ofMul q8 q19 q4 _ (Tropic.spot_intro q8 q19 3 q4 39 rfl rfl) q5 _ (Tropic.spot_intro q8 q19 16 q5 39 rfl rfl) q6 _ (Tropic.spot_intro q8 q19 10 q6 39 rfl rfl) rfl
                                              (@Tropic.Step.prod_nz q8 q4 q5 q6 rfl q176 (Tropic.Step.cmp_z _ _ _ _ q46)))) :); have q193 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q191 _ q192) _ (@Tropic.Mag.plus q8 q19 q112 _
                                              (Tropic.Mag.ofUnit _ _ q112 _ q117) _ (@Tropic.Mag.plus q8 q19 q112 _ (Tropic.Mag.ofUnit _ _ q112 _ q122) _ q126)) :); have q194 := (Tropic.Mag.weak _ _ _ _ _ _
                                              (Tropic.spot_intro q8 q19 19 q17 39 rfl rfl) _ _ (Tropic.spot_intro q8 q19 4 q13 39 rfl rfl) (Classical.byContradiction q170) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q8 q112) :);
                                              have q199 := (fun (q190 : Tropic.Cmp q8 q32 q6 q15) => have q195 := (Tropic.Mag.plus _ _ _ _ q194 _ (@Tropic.Mag.plus q8 q19 q112 _ (@Tropic.Mag.weak q8 q19 q112 q32 q6 _
                                              (Tropic.spot_intro q8 q19 10 q6 39 rfl rfl) q15 _ (Tropic.spot_intro q8 q19 13 q15 39 rfl rfl) q190 (@Tropic.Step.prod_nz q8 q4 q5 q6 rfl q176 (Tropic.Step.cmp_z _ _ _ _ q46))
                                              (Tropic.Mag.twoMark q8 q112)) _ (@Tropic.Mag.weak q8 q19 q112 q32 q13 _ (Tropic.spot_intro q8 q19 4 q13 39 rfl rfl) q4 _ (Tropic.spot_intro q8 q19 3 q4 39 rfl rfl)
                                              (Classical.byContradiction q174) q175 (Tropic.Mag.twoMark q8 q112))) :); have q196 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q19 q112 _ (Tropic.Mag.times _ _ _ _ q139 2) _
                                              (@Tropic.Mag.times q8 q19 q112 _ (@Tropic.Mag.weak q8 q19 q112 q32 q18 _ (Tropic.spot_intro q8 q19 24 q18 39 rfl rfl) _ _ q127 q137 (Tropic.Step.cmp_z _ _ _ _ q116)
                                              (Tropic.Mag.twoMark q8 q112)) 2)) _ q195 :); have q197 := (Tropic.Mag.forceOut _ _ _ _ _ _ q71 _ _ (Tropic.spot_intro q8 q19 19 q17 39 rfl rfl) q43 q78 _ (Tropic.Mag.plus _ _ _ _ q193 _ q196)
                                              (@Tropic.checked q8 q19 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q197 q147) :) :); have q200 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                              (Tropic.spot_intro q8 q19 13 q15 39 rfl rfl) q199 :); have q201 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))) q200 6 :);
                                              have q202 := (Tropic.Lin.plus _ _ _ _ _ q201 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q152 q153) :); have q203 := (Tropic.Lin.plus _ _ _ _ _ q65 _
                                              (Tropic.Lin.plus _ _ _ _ _ q189 _ q202) :); have q205 := (fun (q178 : ¬Tropic.Good q8 true true q6) => Tropic.Lin.finish q8 q19 true q6 true (Tropic.Pack.spot (Nat.pow 39 10))
                                              (Tropic.spot_intro q8 q19 10 q6 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                              (Nat.pow 39 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 6)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7))
                                              (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot
                                              (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 11)) 2)
                                              (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 6)) 1))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 12)) 1)
                                              (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 13)) 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.Pack.spot (Nat.pow 39 12)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))))))) (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) 4)
                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))) 6) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 14)))))) q203 0
                                              (@Tropic.checked q8 q19 _ 39 rfl rfl) q178 :); have q208 := (fun (q30 : Tropic.Good q8 true false q4) => have q177 := (Tropic.Step.prod_sign q8 q4 q5 q6 rfl false false q30
                                              (Classical.byContradiction q49) :); have q206 := (Tropic.Step.sign_zero _ _ q177 (Classical.byContradiction q205) :); (Tropic.Step.prod_nz q8 q4 q5 q6 rfl q176
                                              (Tropic.Step.cmp_z _ _ _ _ q46) q206 :) :); (Tropic.Lin.finish q8 q19 true q4 false (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.spot_intro q8 q19 3 q4 39 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 0)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                             (Nat.pow 39 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot
                                                                                             (Nat.pow 39 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4))
                                                                                             (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 39 2))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q29) 0 q209 q208 :)
                                            exact Classical.byContradiction q211)
  (suffices q0 : ∀ (P : Production) {w : ℝ}, w + Nat.cast (nat_lit 2) ≤ Dial.width P.dial * Nat.cast P.dial.n → OfNat.ofNat (nat_lit 2) * rexp w < OfNat.ofNat (nat_lit 2) ^ P.dial.k from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.toPlayhouse
      let q5 := q4.p
      have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q15 := Playhouse.widthTape q4
      let q16 : (Hy ℝ) := hnatCast (Playhouse.n q4)
      have q20 := @hnatCast._proof_1 ℝ instNatCast (Playhouse.n q4)
      have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q5 q2) => have q40 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), q2 (q6.run i) = q2 (q6.run i)) =>
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q4.p _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
        (Playhouse.widthTape._proof_1 q4) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q15 _ (fun i => Dial.width (q2 (q6.run i)).dial) (@Transfer.Prog.models_empty q6.stage) q18 :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q5 _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
        (sceneOf._proof_1 q5) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf q5) _ (fun i => (q2 (q6.run i)).toScenery) (@Transfer.Prog.models_empty q6.stage) q22 :);
        have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 (sceneOf q5)) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Playhouse.n q4) _ (fun i => (q2 (q6.run i)).dial.n)
        (@Transfer.Prog.models_empty q6.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q16 _ (fun i => Nat.cast (q2 (q6.run i)).dial.n) q19 (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q25) :);
        have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ instMul q15 q16) _ q26 :); have q38 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q6.stage w q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ w _ q8 (@Transfer.Prog.models_empty q6.stage) q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) q11 (@Transfer.tr_std q6.stage ℝ (Nat.cast 2)) :);
        have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ instAdd w 2) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (w + 2) _ (fun i => q8 i + Nat.cast 2)
        (@Transfer.Prog.models_empty q6.stage) q13 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q15 * q16) _ (fun i => Dial.width (q2 (q6.run i)).dial * Nat.cast (q2 (q6.run i)).dial.n) q14 q27 :);
        have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q28 :); have q37 := (fun (q30 : Reidx q6.stage) (q31 : ∀ (i : ShelfModel.Sample), q8 (q30.run i) + Nat.cast 2 ≤ Dial.width (q2 (q6.run (q30.run i))).dial * Nat.cast
        (q2 (q6.run (q30.run i))).dial.n) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ w _ (fun i => q8 (q30.run i)) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q9 q30) :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q4.p _ (fun i => q2 (q6.run (q30.run i))) q32 (Rep.reidx (Rep.reidx q3 q6) q30) :); have q34 := (Transfer.Prog.tr_readProp _ ((fun ρ =>
        2 * rexp ρ.1.2 < 2 ^ ρ.2.dial.k : ((_ : (_ : PUnit.{1}) × ℝ) × Production → Prop)) :) _ _ q33 :); have q36 := (Transfer.finish _ _ q34 (fun (q35 : ShelfModel.Sample) => q0 _ (q31 q35)) :); (Transfer.doneBase q30.stage _ q36 :) :);
        (Transfer.dischargeProof _ _ _ l _ q29 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage Type ℝ) q38 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q40 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q42 :)
      exact Transfer.doneClose _ _ q44); clear w small l; intro P w l)
  have n : 0 < (P.n : ℝ) := P.stage.n_pos
  rw [Gate.Dial.width,div_mul_cancel₀ _ n.ne'] at l
  rw [←log_lt_log_iff (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),log_pow,log_exp]
  norm_num at l
  linarith only [l, Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

namespace Bench
variable {z} (b : z.Bench)

set_option maxHeartbeats 4000000 in
/-- Box bound on a listener's replayed signals. -/
def Tight (w : ℝˢ) (f : z.Via b.R z.String) :=
  @Transfer.Prog.readProp ((ρ : (_ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2)) × Shape (Production.frame
    (delta% (delta% (delta% ρ.1).1).2)).g) × Bundle (Production.frame (delta% (delta% (delta% (delta% ρ.1).1).1).2)).C (delta% ρ.2)) × ℝ) × Shape.Hom (delta% (delta% (delta% ρ.1).1).2)
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (fun ρ => Production.Panel.Tight (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2))
    (@Transfer.Prog.push ((_ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2)) × Shape (Production.frame
    (delta% (delta% (delta% ρ.1).1).2)).g) × Bundle (Production.frame (delta% (delta% (delta% (delta% ρ.1).1).1).2)).C (delta% ρ.2)) × ℝ) (fun ρ => Shape.Hom (delta% (delta% (delta% ρ.1).1).2)
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (Input.Map (feed z) b.R (String z)) (@Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Production.Panel
    (delta% (delta% ρ.1).2) (delta% ρ.2)) × Shape (Production.frame (delta% (delta% (delta% ρ.1).1).2)).g) × Bundle (Production.frame (delta% (delta% (delta% (delta% ρ.1).1).1).2)).C (delta% ρ.2)) (fun ρ => ℝ) (fixed ℝ) (@Transfer.Prog.push
    ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2)) × Shape (Production.frame (delta% (delta% (delta% ρ.1).1).2)).g) (fun ρ => Bundle
    (Production.frame (delta% (delta% (delta% (delta% ρ.1).1).1).2)).C (delta% ρ.2)) (Pool z (delta% b.1)) (@Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Production.Panel
    (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Shape (Production.frame (delta% (delta% (delta% ρ.1).1).2)).g) (Input.shapes (feed z)) (@Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g)
    (fun ρ => Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) (fun ρ => Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2))
    (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
    (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) (delta% (Playhouse.wire z.toPlayhouse z.v z.r).1))) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes
    (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) (delta% (String z).1)) (@thePanel.match_1 (fun x => NSA.Obj.El
    (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) (fun ρ => Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
    (Production.frame (delta% ρ.2)).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1))
    (delta% (Playhouse.wire z.toPlayhouse z.v x).1)))) z.r (fun _ => Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Production.Panel (delta% ρ.2) (Production.Rim (delta% ρ.2))) (fun ρ => Production.soloPanel (delta% ρ.2))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) (fun ρ =>
    Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) (delta% (Playhouse.wire z.toPlayhouse z.v Rack.solo).1))) (by
      (set_option backward.isDefEq.respectTransparency false in
       exact thePanel._proof_3 z.toPlayhouse z.v))) (fun (_ : Unit) => @Transfer.Prog.read ({ ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame (delta% (delta% ρ.1).2)).g // ∃ (x : Finite (Fin (delta% (delta% ρ.1).2))), (delta% ρ.2) = Shape.pi fun (x : Fin (delta% (delta% ρ.1).2)) => Production.Rim (delta% (delta% (delta% ρ.1).1).2) }) (fun ρ => Production.Panel (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2)) (fun (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame (delta% (delta% ρ.1).2)).g // ∃ (x : Finite (Fin (delta% (delta% ρ.1).2))), (delta% ρ.2) = Shape.pi fun (x : Fin (delta% (delta% ρ.1).2)) => Production.Rim (delta% (delta% (delta% ρ.1).1).2) }) => @Eq.rec (Shape (Production.frame (delta% (delta% (delta% (delta% ρ.1).1).1).2)).g) (@Shape.pi (Stage.g (Scenery.stage (delta% (delta% (delta% (delta% ρ.1).1).1).2).toScenery) (Production.shard (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (Fin (delta% (delta% (delta% ρ.1).1).2)) (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact thePanel._proof_1 hpb0))) : ∀ (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame (delta% (delta% ρ.1).2)).g // ∃ (x : Finite (Fin (delta% (delta% ρ.1).2))), (delta% ρ.2) = Shape.pi fun (x : Fin (delta% (delta% ρ.1).2)) => Production.Rim (delta% (delta% (delta% ρ.1).1).2) }), Finite (Fin (delta% (delta% (delta% ρ.1).1).2))) ρ) (fun x => Production.Rim (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun x h => Production.Panel (delta% (delta% (delta% (delta% ρ.1).1).1).2) x) (@Production.piPanel (delta% (delta% (delta% (delta% ρ.1).1).1).2) (Fin (delta% (delta% (delta% ρ.1).1).2)) (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact thePanel._proof_1 hpb0))) : ∀ (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame (delta% (delta% ρ.1).2)).g // ∃ (x : Finite (Fin (delta% (delta% ρ.1).2))), (delta% ρ.2) = Shape.pi fun (x : Fin (delta% (delta% ρ.1).2)) => Production.Rim (delta% (delta% (delta% ρ.1).1).2) }), Finite (Fin (delta% (delta% (delta% ρ.1).1).2))) ρ)) (delta% (delta% ρ.1).2) (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact thePanel._proof_2 hpb0))) : ∀ (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame (delta% (delta% ρ.1).2)).g // ∃ (x : Finite (Fin (delta% (delta% ρ.1).2))), (delta% ρ.2) = Shape.pi fun (x : Fin (delta% (delta% ρ.1).2)) => Production.Rim (delta% (delta% (delta% ρ.1).1).2) }), @Eq (Shape (Production.frame (delta% (delta% (delta% (delta% ρ.1).1).1).2)).g) (@Shape.pi (Stage.g (Scenery.stage (delta% (delta% (delta% (delta% ρ.1).1).1).2).toScenery) (Production.shard (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (Fin (delta% (delta% (delta% ρ.1).1).2)) (thePanel._proof_1 ρ) (fun x => Production.Rim (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (delta% (delta% ρ.1).2)) ρ)) (Transfer.Prog.assumeProof ((ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame (delta% (delta% ρ.1).2)).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame (delta% (delta% ρ.1).2)).g) => ∃ (x : Finite (Fin (delta% (delta% ρ.1).2))), (delta% ρ.2) = Shape.pi fun (x : Fin (delta% (delta% ρ.1).2)) => Production.Rim (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape (Production.frame (delta% ρ.2)).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape (Production.frame (delta% ρ.2)).g) => ∃ (x : Finite (Fin (delta% (delta% (delta% ρ.1).1).2))), (delta% ρ.2) = Shape.pi fun (x : Fin (delta% (delta% (delta% ρ.1).1).2)) => Production.Rim (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Production) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (EjN (OfNat.ofNat (nat_lit 12)))) (delta% z.toPlayhouse.1)) (delta% (Playhouse.wire z.toPlayhouse z.v Rack.big).1))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) => Shape (Production.frame (delta% (delta% ρ.1).2)).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) (EjN (OfNat.ofNat (nat_lit 12)))) (delta% (Playhouse.wire z.toPlayhouse z.v Rack.big).1)) (by
      (set_option backward.isDefEq.respectTransparency false in
       exact piPresent z.toPlayhouse z.v))) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) (fun ρ => Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) (delta% (Playhouse.wire z.toPlayhouse z.v Rack.big).1))) (by
      (set_option backward.isDefEq.respectTransparency false in
       exact thePanel._proof_6 z.toPlayhouse z.v))))) (delta% (delta% b.1).1)) (delta% b.2)) w) f)

set_option maxHeartbeats 4000000 in
lemma tight_mono {w u f} (l : w ≤ u) (h : b.Tight w f) : b.Tight u f := by
  (suffices q0 : ∀ (P : Production) (S : Shape (Production.frame P).g) (F : Production.Panel P S) (capture : Shape (Production.frame P).g) (x : Bundle
     (Production.frame P).C capture) {w u : ℝ}, w ≤ u → ∀ {f : Shape.Hom capture S}, Production.Panel.Tight F x w f → Production.Panel.Tight F x u f from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Production
      let q7 := (Playhouse.showing z.toPlayhouse z.v).p
      let q15 := Input.shapes (Playhouse.input z.toPlayhouse z.v)
      let q24 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
        (Production.frame ρ.2).g) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v z.r).val)
      have q25 := thePanel._proof_3 z.toPlayhouse z.v
      have q26 := piPresent z.toPlayhouse z.v
      have q27 := thePanel._proof_6 z.toPlayhouse z.v
      let q36 := Input.shapes (feed z)
      let q68 := Input.Map (feed z) b.R (String z)
      have q118 := fun (q1 : ShelfModel.Stage) => have q116 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q114 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q7 _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 q7) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((Playhouse.input z.toPlayhouse z.v).f) _ (fun i => Production.frame (q2 (q5.run i)))
        (@Transfer.Prog.models_empty q5.stage) q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q10 :); have q113 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q5.run
        (q12.run i)))).g) (q14 : Rep q12.stage (String z).val q13) => have q111 := (fun (q16 : Reidx q12.stage) (q17 : ∀ (i : ShelfModel.Sample), q13 (q16.run i) = q13 (q16.run i)) => have q18 := (Transfer.Prog.models_push _ (fun ρ =>
        Production) q4 _ z.p _ (fun i => q2 (q5.run (q12.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q16) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape
        (Production.frame ρ.2).g) q15 _ ((Playhouse.wire z.toPlayhouse z.v z.r).val) _ (fun i => q13 (q16.run i)) q18 (@Rep.reidx _ q15 _ _ q13 q14 q16) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Production.Panel ρ.1.2 ρ.2) _ _ q19 :); have q110 := (fun (q21 : Reidx q16.stage) (q22 : (i : ShelfModel.Sample) → Production.Panel (q2 (q5.run (q12.run (q16.run (q21.run i))))) (q13 (q16.run (q21.run i)))) (q23 : @Rep (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q12) q16) q21) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2)
        (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v z.r)))) (fun (i : ShelfModel.Sample) => Production.Panel (q2 (@Reidx.run q1 q5 (@Reidx.run
        (@Reidx.stage q1 q5) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q12) q16 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q12) q16) q21 i))))) (q13 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q12) q16
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q12) q16) q21 i)))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) =>
        Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q25) fun
        (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun
        (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2
        (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) =>
        Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat
        (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q26) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q27) q22) =>
        have q108 := (fun (q28 : Reidx q21.stage) (q29 : ∀ (i : ShelfModel.Sample), q22 (q28.run i) = q22 (q28.run i)) => have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q7) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ q7 _ _ (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q16) q21) q28)) :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q5.run (q12.run (q16.run (q21.run (q28.run i))))))) (@Transfer.Prog.models_empty q28.stage) q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Shape ρ.2.g) _ _ q31 :); have q107 := (fun (q33 : Reidx q28.stage) (q34 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q5.run (q12.run (q16.run (q21.run (q28.run (q33.run i)))))))).g) (q35 : Rep q33.stage b.R.val q34) =>
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q7 _ (fun i => q2 (q5.run (q12.run (q16.run (q21.run (q28.run (q33.run i))))))) (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q16) q21) q28) q33) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q7) _ q37 :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q5.run (q12.run (q16.run (q21.run (q28.run (q33.run i)))))))) (@Transfer.Prog.models_empty q33.stage) q38 :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q36 _ b.R.val _ q34 q39 q35 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q40 :); have q61 := (Rep.reidx (@Rep.reidx _ q15 _ _ _
        (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ q13 q14 q16) q21) q28) q33 :); have q106 := (fun (q42 : Reidx q33.stage) (q43 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q5.run (q12.run (q16.run (q21.run (q28.run
        (q33.run (q42.run i))))))))).C (q34 (q42.run i))) (q44 : Rep q42.stage b.x q43) => have q56 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q12) q16) q21) q28) q33) q42 :); have q104 := (fun (q45 : Reidx q42.stage) (q46 : ∀ (i : ShelfModel.Sample), q43 (q45.run i) = q43 (q45.run i)) => have q69 := (Rep.reidx (@Rep.reidx _ q24 _ _ _
        (@Rep.reidx _ q24 _ _ _ (@Rep.reidx _ q24 _ _ q22 q23 q28) q33) q42) q45 :); have q102 := (fun (q47 : ShelfModel.Sample → ℝ) (q48 : Rep q45.stage w q47) => have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ w _ q47
        (@Transfer.Prog.models_empty q45.stage) q48 :); have q100 := (fun (q49 : ShelfModel.Sample → ℝ) (q50 : Rep q45.stage u q49) => have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ u _ q49 q51 q50 :);
        have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q52 :); have q99 := (fun (q54 : Reidx q45.stage) (q55 : ∀ (i : ShelfModel.Sample), q47 (q54.run i) ≤ q49 (q54.run i)) => have q57 := (Transfer.Prog.models_push _
        (fun ρ => Production) q4 _ q7 _ (fun i => q2 (q5.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q54.run i)))))))))) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx (Rep.reidx q56 q45) q54) :);
        have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q7) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q5.run (q12.run (q16.run (q21.run
        (q28.run (q33.run (q42.run (q45.run (q54.run i))))))))))) (@Transfer.Prog.models_empty q54.stage) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q36 _ b.R.val _ (fun i => q34 (q42.run (q45.run
        (q54.run i)))) q59 (@Rep.reidx _ q36 _ _ _ (@Rep.reidx _ q36 _ _ _ (@Rep.reidx _ q36 _ _ q34 q35 q42) q45) q54) :); have q62 := (Rep.reidx (Rep.reidx (Rep.reidx q61 q42) q45) q54 :); have q63 := (Transfer.Prog.models_push _
        (fun ρ => Shape ρ.1.2.g) q36 _ ((String z).val) _ (fun i => q13 (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q54.run i)))))))) q60 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Shape.Hom ρ.1.2 ρ.2) _ _ q63 :); have q98 := (fun (q65 : Reidx q54.stage) (q66 : (i : ShelfModel.Sample) → Shape.Hom (q34 (q42.run (q45.run (q54.run (q65.run i))))) (q13 (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q54.run
        (q65.run i)))))))))) (q67 : Rep q65.stage f q66) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q54.run
        (q65.run i))))))))))) (@Transfer.Prog.models_empty q65.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q56 q45) q54) q65) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _
        ((String z).val) _ (fun i => q13 (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q54.run (q65.run i))))))))) q70 (Rep.reidx q62 q65) :); have q72 := (Rep.reidx (Rep.reidx q69 q54) q65 :);
        have q73 := (@Transfer.Prog.models_push.{2, 1} q65.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) q24 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Shape (Production.frame ρ.2).g) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) (String z).val) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p)
        (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2
        (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p)
        (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active
        (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q25) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery)
        (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery)
        (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) =>
        Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g)
        (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2))
        (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN
        (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) =>
        Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes
        (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun
        (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun
        (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q26) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val
        (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q27) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q54.run (q65.run i))))))))))⟩, q13 (q16.run (q21.run (q28.run (q33.run (q42.run
        (q45.run (q54.run (q65.run i))))))))⟩) (fun i => q22 (q28.run (q33.run (q42.run (q45.run (q54.run (q65.run i))))))) q71 (Rep.reidx (Rep.reidx q69 q54) q65) :); have q74 := (Rep.reidx (@Rep.reidx _ q36 _ _ _ (@Rep.reidx _ q36 _ _ _
        (@Rep.reidx _ q36 _ _ q34 q35 q42) q45) q54) q65 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.2).g) q36 _ b.R.val _ (fun i => q34 (q42.run (q45.run (q54.run (q65.run i))))) q73 q74 :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q43 (q45.run (q54.run (q65.run i)))) q75 (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _
        (@Rep.reidx _ _ _ b.x q43 q44 q45) q54) q65) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ w _ (fun i => q47 (q54.run (q65.run i))) q76 (Rep.reidx (Rep.reidx q48 q54) q65) :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.1.1.1.2) q68 _ f _ q66 q77 q67 :); have q79 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Panel.Tight ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q78 :);
        have q97 := (fun (q80 : Reidx q65.stage) (q81 : ∀ (i : ShelfModel.Sample), Production.Panel.Tight (q22 (q28.run (q33.run (q42.run (q45.run (q54.run (q65.run (q80.run i)))))))) (q43 (q45.run (q54.run (q65.run (q80.run i))))) (q47
        (q54.run (q65.run (q80.run i)))) (q66 (q80.run i))) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q54.run (q65.run
        (q80.run i)))))))))))) (@Transfer.Prog.models_empty q80.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q56 q45) q54) q65) q80) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Shape
        (Production.frame ρ.2).g) q15 _ ((String z).val) _ (fun i => q13 (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q54.run (q65.run (q80.run i)))))))))) q82 (Rep.reidx (Rep.reidx q62 q65) q80) :);
        have q84 := (Rep.reidx q72 q80 :); have q85 := (@Transfer.Prog.models_push.{2, 1} q80.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) q24 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) (String z).val) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El
        (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q25) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery)
        (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery)
        (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) =>
        Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g)
        (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2))
        (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN
        (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) =>
        Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes
        (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun
        (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun
        (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q26) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val
        (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q27) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q54.run (q65.run (q80.run i)))))))))))⟩, q13 (q16.run (q21.run (q28.run (q33.run
        (q42.run (q45.run (q54.run (q65.run (q80.run i)))))))))⟩) (fun i => q22 (q28.run (q33.run (q42.run (q45.run (q54.run (q65.run (q80.run i)))))))) q83 (Rep.reidx q72 q80) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Shape
        (Production.frame ρ.1.1.2).g) q36 _ b.R.val _ (fun i => q34 (q42.run (q45.run (q54.run (q65.run (q80.run i)))))) q85 (@Rep.reidx _ q36 _ _ _ q74 q80) :); have q87 := (Rep.reidx (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _
        (@Rep.reidx _ _ _ b.x q43 q44 q45) q54) q65) q80 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q43 (q45.run (q54.run (q65.run
        (q80.run i))))) q86 q87 :); have q89 := (Rep.reidx (Rep.reidx (Rep.reidx q50 q54) q65) q80 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ u _ (fun i => q49 (q54.run (q65.run (q80.run i)))) q88 q89 :);
        have q91 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.1.1.1.2) q68 _ f _ (fun i => q66 (q80.run i)) q90 (@Rep.reidx _ q68 _ f q66 q67 q80) :); have q92 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Production.Panel.Tight ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q91 :); have q95 := (fun (q93 : ShelfModel.Sample) => q0 _ _ _ _ _ (q55 (q65.run (q80.run q93))) (q81 q93) :); (Transfer.doneBase q80.stage _ (Transfer.finish
        (Tight b u f) _ q92 q95) :) :); (Transfer.dischargeProof _ _ _ h _ q79 q97 :) :); (Transfer.discharge _ _ q68 _ _ q64 q98 :) :); (Transfer.dischargeProof _ _ _ l _ q53 q99 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q45.stage Type ℝ) q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q45.stage Type ℝ) q102 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q43 q43 q44 q44) q104 :) :);
        (Transfer.discharge _ _ (Pool z b.R) _ _ q41 q106 :) :); (Transfer.discharge _ _ q36 _ _ q32 q107 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q22 q22 q23 q23) q108 :) :);
        (Transfer.discharge _ _ _ _ _ q20 q110 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ q15 _ _ _ q13 q13 q14 q14) q111 :) :); (Transfer.discharge _ _ q15 _ _ q11 q113 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q114 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q116 :)
      exact Transfer.doneClose _ _ q118); clear w u f l h; intro P S F capture x w u l f h); exact h.mono l

abbrev Short := b.Tight z.loud
abbrev Mild := b.Tight (5 * z.loud)

lemma mild {f} (h : b.Short f) : b.Mild f :=
  b.tight_mono (by (set_option backward.isDefEq.respectTransparency false in
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                    let q5 : (Hy ℝ) := hnatCast (Playhouse.n z.toPlayhouse)
                    let q6 := Playhouse.master z.toPlayhouse * q5
                    have q7 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 0 (fun h => 5 * loud z) (Tropic.fork q4 1 (fun h => q6) fun h => Tropic.Op.sub q4 q6 (5 * loud z)) }) 0 (5 * loud z) 15 rfl rfl
                    have q8 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 0 (fun h => 5 * loud z) (Tropic.fork q4 1 (fun h => q6) fun h => Tropic.Op.sub q4 q6 (5 * loud z)) }) 1 q6 15 rfl rfl
                    have q9 := Tropic.Op.scaleMul q4 5 q6 (5 * loud z) 1 5 rfl (Tropic.Op.castRow q4 5)
                    have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 15 rfl rfl) _ _ q7 q6 _ q8 (@Tropic.Op.subRow q4 q6 _))
                    have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ q7 _ _ q8 _ _ q9) _ q10
                    have q15 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 0 (fun h => 5 * loud z) (Tropic.fork q4 1 (fun h => q6) fun h => Tropic.Op.sub q4 q6 (5 * loud z)) }) 2 (Tropic.Op.sub q4 q6 (5 * loud z)) 15 rfl rfl
                    let q20 := Playhouse.bar z.toPlayhouse ^ 2
                    have q22 := fun (q19 : Tropic.Good q4 false false q20) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q20 1 rfl) q19)
                    have q23 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (Playhouse.high z.toPlayhouse).G) q5 (hnatCast (Playhouse.high z.toPlayhouse).T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
                    have q26 := fun (q24 : ¬Tropic.Good q4 true false q5) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast (Playhouse.high z.toPlayhouse).n) 0) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _
                      (@Settings.on_n _)) (Tropic.Step.sign_cover _ _ q24)
                    have q27 := Tropic.Step.prod_sign q4 q20 q5 q6 rfl false false (@Tropic.Step.pow_even q4 _ q20 1 rfl) (Classical.byContradiction q26)
                    have q29 := fun (q18 : Tropic.Good q4 true true q6) => Tropic.Step.prod_nz q4 q20 q5 q6 rfl q22 (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Step.sign_zero _ _ q27 q18)
                    have q31 := fun (q1 : ¬loud z ≤ 5 * loud z) => have q14 := (fun (q12 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q6 (5 * loud z))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q6 _) (@Tropic.Step.sign_cover q4 _ q12)) :);
                      have q16 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q15 (Classical.byContradiction q14) :); have q17 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q11) (Tropic.Pack.spot (Nat.pow 15 2)) q16 :);
                      (Tropic.Lin.finish q4 ({ base := 15, env := Tropic.fork q4 0 (fun h => 5 * loud z) (Tropic.fork q4 1 (fun h => q6) fun h => Tropic.Op.sub q4 q6 (5 * loud z)) }) true q6 true (Tropic.Pack.spot (Nat.pow 15 1))
                         (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                         (Nat.pow 15 1)) 5))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))
                         (Tropic.Pack.spot (Nat.pow 15 2))) q17 3 (@Tropic.checked q4 _ _ 15 rfl rfl) q29 :)
                    exact Classical.byContradiction q31)) h

variable [z.toPlayhouse.OffBook]

set_option maxHeartbeats 4000000 in
lemma short_spool {k g f} (pr : z.Projects b.x (z.lot k) g)
    (p : Advert.Print f k)
    {a} (h : z.Size (f.width a)) :
    b.Short ((z.spool a).comp g) := by
  have le : (z.n : ℝˢ) * (f.width a - z.fold) ≤ z.loud := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((sub_le_self _ (by (set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1
                           let q2 := Playhouse.fold z.toPlayhouse
                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                           have q5 := Tropic.spot_intro q4 (({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q2 ((Playhouse.fader z.toPlayhouse)⁻¹ ^ 10)) (Tropic.fork q4 1 (fun h => (Playhouse.fader z.toPlayhouse)⁻¹ ^ 10)
                             fun h => q2) } : (Tropic.Basis q4)) :) 0 (Tropic.Op.sub q4 q2 ((Playhouse.fader z.toPlayhouse)⁻¹ ^ 10) :) 7 rfl rfl
                           have q6 := Tropic.spot_intro q4 (({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q2 ((Playhouse.fader z.toPlayhouse)⁻¹ ^ 10)) (Tropic.fork q4 1 (fun h => (Playhouse.fader z.toPlayhouse)⁻¹ ^ 10)
                             fun h => q2) } : (Tropic.Basis q4)) :) 1 ((Playhouse.fader z.toPlayhouse)⁻¹ ^ 10 :) 7 rfl rfl
                           have q7 := Tropic.spot_intro q4 (({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q2 ((Playhouse.fader z.toPlayhouse)⁻¹ ^ 10)) (Tropic.fork q4 1 (fun h => (Playhouse.fader z.toPlayhouse)⁻¹ ^ 10)
                             fun h => q2) } : (Tropic.Basis q4)) :) 2 q2 7 rfl rfl
                           have q8 := Tropic.Op.subRow q4 q2 ((Playhouse.fader z.toPlayhouse)⁻¹ ^ 10 :)
                           have q9 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 q8)
                           have q10 := And.left (@And.right _ _ (@And.right _ _ (@Playhouse.weather _ qi1)))
                           have q11 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q2 ((Playhouse.fader z.toPlayhouse)⁻¹ ^ 10)) :) (@Tropic.Op.eqSub q4 q2 _) q10
                           have q12 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ q5 (Tropic.Step.of_zero _ _ false q11)
                           have q13 := Tropic.Lin.ofGood _ _ true q2 false _ _ q6 (@Tropic.Step.pow_even q4 _ _ 5 rfl)
                           have q14 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 1)) q13 (Tropic.Pack.spot (Nat.pow 7 0)) q12
                           have q15 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q9) _ q14
                           have q16 := Tropic.checked q4 (({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q2 ((Playhouse.fader z.toPlayhouse)⁻¹ ^ 10)) (Tropic.fork q4 1 (fun h => (Playhouse.fader z.toPlayhouse)⁻¹ ^ 10)
                             fun h => q2) } : (Tropic.Basis q4)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                             (Nat.pow 7 2)) 1))) 7 rfl rfl
                           have q18 := fun (q1 : ¬0 ≤ q2) => Tropic.Lin.finish _ _ _ _ false _ q7 _ q15 0 q16 q1
                           exact Classical.byContradiction q18))).trans h.2)
      (by (set_option backward.isDefEq.respectTransparency false in
           let q2 : (Hy ℝ) := hnatCast (Playhouse.n z.toPlayhouse)
           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
           let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
           have q7 := fun (q3 : ¬Tropic.Good q5 true false q2) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast (Playhouse.high z.toPlayhouse).n) 0) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _
             (@Settings.on_n _)) (Tropic.Step.sign_cover _ _ q3)
           have q8 := fun (q1 : ¬0 ≤ q2) => q1 (Classical.byContradiction q7)
           exact Classical.byContradiction q8))
  apply b.tight_mono le
  have t := z.curtain
  (suffices q0 : ∀ (P : Production), ∀ (S : Shape (Production.frame P).g), ∀ (F : Production.Panel P S), ∀ (capture : Shape (Production.frame P).g), ∀ (x : Bundle
     (Production.frame P).C capture), ∀ {x18 : P.U}, ∀ {x19 : Shape.Hom capture (Production.Panel.Sock F)}, (FQ.Projects x (Production.Panel.lot F x18) x19) → ∀ {x21 : Flyer P.toScenery}, (Flyer.Print x21 (P.item x18).sku
     (Scenery.tix P.toScenery)) → (Scenery.Curtained P.toScenery) → ∀ {x24 : Scenery.Path P.toScenery}, @Production.Panel.Tight P S F capture x (Nat.cast P.dial.n * (Flyer.span x21 x24 - Scenery.fold P.toScenery)) (@LinearMap.comp (Grid.𝕜
     (Production.frame P).g) (Grid.𝕜 (Production.frame P).g) (Grid.𝕜 (Production.frame P).g) capture.Sig ((Production.Panel.Sock F).Sig) S.Sig _ _ _ _ ((Production.Panel.Sock F).add.toAddCommMonoid) _ capture.mod
     ((Production.Panel.Sock F).mod) S.mod (RingHom.id (Grid.𝕜 (Production.frame P).g)) (RingHom.id (Grid.𝕜 (Production.frame P).g)) (RingHom.id (Grid.𝕜 (Production.frame P).g)) (Input.knobs._proof_2
     ⟨⟨⟨⟨⟨⟨PUnit.unit, Production.frame P⟩, capture⟩, Production.Panel.Sock F⟩, S⟩, Production.Panel.spool F x24⟩, x19⟩) (Production.Panel.spool F x24) x19) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Production
      let q5 := z.toPlayhouse
      let q6 := q5.p
      let q9 := (Playhouse.showing q5 z.v).p
      let q17 := Input.shapes (Playhouse.input q5 z.v)
      let q26 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
        (Production.frame ρ.2).g) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v z.r).val)
      have q27 := thePanel._proof_3 q5 z.v
      have q28 := piPresent q5 z.v
      have q29 := thePanel._proof_6 q5 z.v
      let q38 := Input.shapes (feed z)
      have q62 := OAI.NumberTheory.EllipticRank.Casting.Run.sock_vol._proof_1 z
      have q63 := OAI.NumberTheory.EllipticRank.Casting.Run.sock_vol._proof_4 z
      have q64 := OAI.NumberTheory.EllipticRank.Casting.Run.Voices._proof_3 z
      let q73 := Input.Map (feed z) b.R (Sock z)
      let q120 : (Hy ℝ) := hnatCast (Playhouse.n q5)
      let q121 := Advert.width f a - Playhouse.fold q5
      have q122 := @hnatCast._proof_1 ℝ Real.instNatCast (Playhouse.n q5)
      have q129 := @instSubHy._proof_1 ℝ Real.instSub (Advert.width f a) (Playhouse.fold q5)
      let q138 := q120 * q121
      have q140 := @Input.knobs._proof_3 (feed z) b.R (Sock z) (String z) (spool z a) g
      have q186 := fun (q1 : ShelfModel.Stage) => have q184 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q6 q2) => have q182 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), q2 (q7.run i) = q2 (q7.run i)) =>
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q9 _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 q9) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((Playhouse.input q5 z.v).f) _ (fun i => Production.frame (q2 (q7.run i))) (@Transfer.Prog.models_empty q7.stage) q11 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q12 :); have q181 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q7.run (q14.run i)))).g) (q16 : Rep q14.stage
        (String z).val q15) => have q179 := (fun (q18 : Reidx q14.stage) (q19 : ∀ (i : ShelfModel.Sample), q15 (q18.run i) = q15 (q18.run i)) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run
        (q14.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q18) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q17 _
        ((Playhouse.wire q5 z.v z.r).val) _ (fun i => q15 (q18.run i)) q20 (@Rep.reidx _ q17 _ _ q15 q16 q18) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Panel ρ.1.2 ρ.2) _ _ q21 :); have q178 := (fun
        (q23 : Reidx q18.stage) (q24 : (i : ShelfModel.Sample) → Production.Panel (q2 (q7.run (q14.run (q18.run (q23.run i))))) (q15 (q18.run (q23.run i)))) (q25 : @Rep (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q14) q18) q23) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v z.r)))) (fun (i : ShelfModel.Sample) => Production.Panel (q2 (@Reidx.run q1 q7 (@Reidx.run
        (@Reidx.stage q1 q7) q14 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q14) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q14) q18) q23 i))))) (q15 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q14) q18
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q14) q18) q23 i)))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) =>
        Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q27) fun
        (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun
        (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2
        (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) =>
        Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat
        (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q28) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q29) q24) =>
        have q176 := (fun (q30 : Reidx q23.stage) (q31 : ∀ (i : ShelfModel.Sample), q24 (q30.run i) = q24 (q30.run i)) => have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q9) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ q9 _ _ (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q18) q23) q30)) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q7.run (q14.run (q18.run (q23.run (q30.run i))))))) (@Transfer.Prog.models_empty q30.stage) q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Shape ρ.2.g) _ _ q33 :); have q175 := (fun (q35 : Reidx q30.stage) (q36 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run i)))))))).g) (q37 : Rep q35.stage b.R.val q36) =>
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q9 _ (fun i => q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run i))))))) (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q18) q23) q30) q35) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q9) _ q39 :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run i)))))))) (@Transfer.Prog.models_empty q35.stage) q40 :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q38 _ b.R.val _ q36 q41 q37 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q42 :); have q57 := (Rep.reidx (@Rep.reidx _ q17 _ _ _
        (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ q15 q16 q18) q23) q30) q35 :); have q174 := (fun (q44 : Reidx q35.stage) (q45 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q7.run (q14.run (q18.run (q23.run (q30.run
        (q35.run (q44.run i))))))))).C (q36 (q44.run i))) (q46 : Rep q44.stage b.x q45) => have q49 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q14) q18) q23) q30) q35) q44 :); have q172 := (fun (q47 : Reidx q44.stage) (q48 : ∀ (i : ShelfModel.Sample), q45 (q47.run i) = q45 (q47.run i)) => have q50 := (Transfer.Prog.models_push _ (fun ρ =>
        Production) q4 _ q5.p _ (fun i => q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run i))))))))) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx q49 q47) :); have q51 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.2.U) _ _ q50 :); have q61 := (Rep.reidx (@Rep.reidx _ q26 _ _ _ (@Rep.reidx _ q26 _ _ _ (@Rep.reidx _ q26 _ _ q24 q25 q30) q35) q44) q47 :); have q170 := (fun (q52 : Reidx q47.stage) (q53 : (i : ShelfModel.Sample) → (q2
        (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run i)))))))))).U) (q54 : Rep q52.stage k q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i =>
        Production.frame (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run i))))))))))) (@Transfer.Prog.models_empty q52.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 q9) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q9 _ _ (@Transfer.Prog.models_empty q52.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q49 q47) q52))) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q38 _ b.R.val _
        (fun i => q36 (q44.run (q47.run (q52.run i)))) q55 (@Rep.reidx _ q38 _ _ _ (@Rep.reidx _ q38 _ _ _ (@Rep.reidx _ q38 _ _ q36 q37 q44) q47) q52) :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx q57 q44) q47) q52 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run i)))))))))) (@Transfer.Prog.models_empty q52.stage)
        (@Rep.reidx _ q4 _ _ _ (Rep.reidx q49 q47) q52) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q17 _ ((String z).val) _ (fun i => q15 (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run
        (q52.run i)))))))) q59 q58 :); have q65 := (Rep.reidx q61 q52 :); have q66 := (@Transfer.Prog.models_push.{2, 1} q52.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ =>
        Production.Panel ρ.1.2 ρ.2) q26 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (String z).val)
        (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2)
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q62) fun
        (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun
        (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2
        (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) =>
        Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat
        (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q63) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q64) (fun i =>
        ⟨⟨PUnit.unit, q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run i)))))))))⟩, q15 (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run i)))))))⟩) (fun i => q24 (q30.run (q35.run (q44.run
        (q47.run (q52.run i)))))) q60 (Rep.reidx q61 q52) :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (Sock._proof_1 z) _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q38 _ ((Sock z).val) _ (fun i =>
        Production.Panel.Sock (q24 (q30.run (q35.run (q44.run (q47.run (q52.run i))))))) q56 q67 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q68 :); have q169 := (fun (q70 : Reidx q52.stage)
        (q71 : (i : ShelfModel.Sample) → Shape.Hom (q36 (q44.run (q47.run (q52.run (q70.run i))))) (Production.Panel.Sock (q24 (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run i))))))))) (q72 : Rep q70.stage g q71) =>
        have q74 := (Rep.reidx (@Rep.reidx _ q38 _ _ _ (@Rep.reidx _ q38 _ _ _ (@Rep.reidx _ q38 _ _ q36 q37 q44) q47) q52) q70 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q14.run
        (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run i))))))))))) (@Transfer.Prog.models_empty q70.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q49 q47) q52) q70) :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q38 _ b.R.val _ (fun i => q36 (q44.run (q47.run (q52.run (q70.run i))))) q75 q74 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _
        (Sock._proof_1 z) _ (@Transfer.Prog.models_push _ _ _ q26 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q17 _ _ _ _ q75 (@Rep.reidx _ q17 _ _ _ q58 q70)) (@Rep.reidx _ q26 _ _ _ q65 q70)) :); have q78 := (Transfer.Prog.models_push _
        (fun ρ => Shape (Production.frame ρ.1.2).g) q38 _ ((Sock z).val) _ (fun i => Production.Panel.Sock (q24 (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run i)))))))) q76 q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ =>
        Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z b.R) _ b.x _ (fun i => q45 (q47.run (q52.run (q70.run i)))) q78 (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x q45 q46 q47) q52) q70) :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q17 _ ((String z).val) _ (fun i => q15 (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run i))))))))) q75
        (@Rep.reidx _ q17 _ _ _ q58 q70) :); have q81 := (Rep.reidx q65 q70 :); have q82 := (@Transfer.Prog.models_push.{2, 1} q70.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ =>
        Production.Panel ρ.1.2 ρ.2) q26 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (String z).val)
        (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2)
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q62) fun
        (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun
        (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2
        (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) =>
        Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat
        (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q63) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q64) (fun i =>
        ⟨⟨PUnit.unit, q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run i))))))))))⟩, q15 (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run i))))))))⟩) (fun i => q24 (q30.run
        (q35.run (q44.run (q47.run (q52.run (q70.run i))))))) q80 (Rep.reidx q65 q70) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.U) (Playhouse.Tickets q5) _ k _ (fun i => q53 (q70.run i)) q82 (Rep.reidx q54 q70) :);
        have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (lot._proof_1 z k) _ q83 :); have q85 := (@Transfer.Prog.models_push q70.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape
        (Production.frame ρ.1.2).g) × Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (fun ρ => Bundle (Production.frame ρ.1.1.1.2).C ρ.1.2) (Pool z (Sock z)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z b.R) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ =>
        Shape (Production.frame ρ.1.2).g) q38 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q38 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) b.R.val)
        (Sock z).val) b.x) (Run.lot z k) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run i))))))))))⟩, q36 (q44.run (q47.run (q52.run
        (q70.run i))))⟩, Production.Panel.Sock (q24 (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run i)))))))⟩, q45 (q47.run (q52.run (q70.run i)))⟩) (fun i => Production.Panel.lot (q24 (q30.run (q35.run (q44.run (q47.run (q52.run
        (q70.run i))))))) (q53 (q70.run i))) q79 q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q73 _ g _ q71 q85 q72 :); have q87 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        FQ.Projects ρ.1.1.2 ρ.1.2 ρ.2) _ _ q86 :); have q168 := (fun (q88 : Reidx q70.stage) (q89 : ∀ (i : ShelfModel.Sample), FQ.Projects (q45 (q47.run (q52.run (q70.run (q88.run i))))) (Production.Panel.lot (q24 (q30.run (q35.run (q44.run
        (q47.run (q52.run (q70.run (q88.run i)))))))) (q53 (q70.run (q88.run i)))) (q71 (q88.run i))) => have q90 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q14.run (q18.run (q23.run (q30.run
        (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run i)))))))))))) (@Transfer.Prog.models_empty q88.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q49 q47) q52) q70) q88) :);
        have q91 := (Transfer.Prog.rep_readType _ (fun ρ => Flyer ρ.2.toScenery) _ _ q90 :); have q117 := (Rep.reidx (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x q45 q46 q47) q52) q70) q88 :); have q166 := (fun
        (q92 : Reidx q88.stage) (q93 : (i : ShelfModel.Sample) → Flyer (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run i))))))))))))).toScenery) (q94 : Rep q92.stage f q93) =>
        have q95 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q49 q47) q52) q70) q88) q92 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run
        (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run i))))))))))))) (@Transfer.Prog.models_empty q92.stage) q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ =>
        Flyer ρ.2.toScenery) (Playhouse.Adverts q5) _ f _ q93 q96 q94 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.U) (Playhouse.Tickets q5) _ k _ (fun i => q53 (q70.run (q88.run (q92.run i)))) q97 (@Rep.reidx _ _ _ k _
        (@Rep.reidx _ _ _ k _ (Rep.reidx q54 q70) q88) q92) :); have q99 := (Transfer.Prog.tr_readProp _ (fun ρ => Flyer.Print ρ.1.2 (ρ.1.1.2.item ρ.2).sku (Scenery.tix ρ.1.1.2.toScenery)) _ _ q98 :); have q165 := (fun
        (q100 : Reidx q92.stage) (q101 : ∀ (i : ShelfModel.Sample), Flyer.Print (q93 (q100.run i)) ((q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run
        (q100.run i)))))))))))))).item (q53 (q70.run (q88.run (q92.run (q100.run i)))))).sku (Scenery.tix (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run
        (q100.run i)))))))))))))).toScenery)) => have q110 := (Rep.reidx (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ _ q58 q70) q88) q92) q100 :); have q163 := (fun (q102 : Reidx q100.stage)
        (q103 : ∀ (i : ShelfModel.Sample), Scenery.Curtained (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run i))))))))))))))).toScenery) =>
        have q104 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run i)))))))))))))))
        (@Transfer.Prog.models_empty q102.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q95 q100) q102) :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Path ρ.2.toScenery) _ _ q104 :); have q112 := (Rep.reidx
        (@Rep.reidx _ q26 _ _ _ (@Rep.reidx _ q26 _ _ _ (@Rep.reidx _ q26 _ _ _ q81 q88) q92) q100) q102 :); have q115 := (Rep.reidx (@Rep.reidx _ q38 _ _ _ (@Rep.reidx _ q38 _ _ _ (@Rep.reidx _ q38 _ _ _ q74 q88) q92) q100) q102 :);
        have q118 := (Rep.reidx (Rep.reidx (Rep.reidx q117 q92) q100) q102 :); have q151 := (Rep.reidx (@Rep.reidx _ q73 _ g _ (@Rep.reidx _ q73 _ g _ (@Rep.reidx _ q73 _ g q71 q72 q88) q92) q100) q102 :); have q161 := (fun
        (q106 : Reidx q102.stage) (q107 : (i : ShelfModel.Sample) → Scenery.Path (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run
        (q106.run i)))))))))))))))).toScenery) (q108 : Rep q106.stage a q107) => have q109 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run
        (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run (q106.run i)))))))))))))))) (@Transfer.Prog.models_empty q106.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q95 q100) q102) q106) :);
        have q111 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q17 _ ((String z).val) _ (fun i => q15 (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run
        (q106.run i)))))))))))))) q109 (Rep.reidx (Rep.reidx q110 q102) q106) :); have q113 := (Rep.reidx q112 q106 :); have q114 := (@Transfer.Prog.models_push.{2, 1} q106.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) q26 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Production) q4 Transfer.Prog.empty q6) (String z).val) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) =>
        Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q27) fun
        (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun
        (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2
        (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) =>
        Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat
        (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q28) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q29) (fun i =>
        ⟨⟨PUnit.unit, q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run (q106.run i)))))))))))))))⟩, q15 (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run
        (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run (q106.run i)))))))))))))⟩) (fun i => q24 (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run (q106.run i)))))))))))) q111
        (Rep.reidx q112 q106) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.2).g) q38 _ b.R.val _ (fun i => q36 (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run
        (q106.run i)))))))))) q114 (Rep.reidx q115 q106) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q45 (q47.run (q52.run (q70.run (q88.run (q92.run
        (q100.run (q102.run (q106.run i))))))))) q116 (Rep.reidx q118 q106) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run
        (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run (q106.run i)))))))))))))))) (@Transfer.Prog.models_empty q106.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q95 q100) q102) q106) :);
        have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf q6) _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q30.run
        (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run (q106.run i)))))))))))))))).toScenery) (@Transfer.Prog.models_empty q106.stage) q124 :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _
        (snapshot._proof_5 (sceneOf q6)) _ q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Playhouse.n q5) _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run
        (q88.run (q92.run (q100.run (q102.run (q106.run i)))))))))))))))).dial.n) (@Transfer.Prog.models_empty q106.stage) q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q120 _ (fun i => Nat.cast (q2 (q7.run
        (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run (q106.run i)))))))))))))))).dial.n) (@Transfer.Prog.models_empty q106.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q122 _ q127) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts q5) _ f _ (fun i => q93 (q100.run (q102.run (q106.run i)))) q109 (@Rep.reidx _ _ _ f _
        (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q93 q94 q100) q102) q106) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Path ρ.1.2.toScenery) (Playhouse.Path q5) _ a _ q107 q130 q108 :);
        have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (@Advert.width._proof_1 q5 f a) _ q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Advert.width f a) _ (fun i => Flyer.span (q93 (q100.run (q102.run
        (q106.run i)))) (q107 i)) (@Transfer.Prog.models_empty q106.stage) q132 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.fold._proof_1 q5) _ q109 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (Playhouse.fold q5) _ (fun i => Scenery.fold (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run (q106.run i)))))))))))))))).toScenery) q133 q134 :);
        have q136 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q121 _ (fun i => Flyer.span (q93 (q100.run (q102.run (q106.run i)))) (q107 i) - Scenery.fold (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run
        (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run (q106.run i)))))))))))))))).toScenery) q128 (Transfer.Prog.rep_read _ _ _ _ _ q129 _ q135) :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q120 q121) _ q136 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q138 _ (fun i => Nat.cast (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run
        (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run (q106.run i)))))))))))))))).dial.n * (Flyer.span (q93 (q100.run (q102.run (q106.run i)))) (q107 i) - Scenery.fold (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run
        (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run (q106.run i)))))))))))))))).toScenery)) q119 q137 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q9 _ (fun i => q2 (q7.run (q14.run
        (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run (q106.run i)))))))))))))))) (@Transfer.Prog.models_empty q106.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q95 q100) q102) q106) :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q9) _ q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i =>
        Production.frame (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run (q106.run i))))))))))))))))) (@Transfer.Prog.models_empty q106.stage) q142 :);
        have q144 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q38 _ b.R.val _ (fun i => q36 (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run (q106.run i)))))))))) q143 (Rep.reidx q115 q106) :);
        have q145 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q38 _ ((Sock z).val) _ (fun i => Production.Panel.Sock (q24 (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run
        (q106.run i))))))))))))) q144 (@Transfer.Prog.rep_read _ _ _ _ _ q38 (Sock._proof_1 z) _ (@Transfer.Prog.models_push _ _ _ q26 _ _ _ _ q111 q113)) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q38 _
        ((String z).val) _ (fun i => q15 (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run (q106.run i)))))))))))))) q145 (Rep.reidx (Rep.reidx q110 q102) q106) :);
        have q147 := (@Transfer.Prog.models_push.{2, 1} q106.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) q26 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (String z).val) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p)
        (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2
        (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p)
        (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active
        (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q62) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery)
        (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery)
        (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) =>
        Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g)
        (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2))
        (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN
        (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) =>
        Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes
        (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun
        (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun
        (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q63) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val
        (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q64) (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run
        (q106.run i)))))))))))))))⟩, q15 (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run (q106.run i)))))))))))))⟩) (fun i => q24 (q30.run (q35.run (q44.run (q47.run (q52.run
        (q70.run (q88.run (q92.run (q100.run (q102.run (q106.run i)))))))))))) q111 q113 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Path ρ.1.1.2.toScenery) (Playhouse.Path q5) _ a _ q107 q147 q108 :);
        have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (spool._proof_1 z a) _ q148 :); have q150 := (@Transfer.Prog.models_push q106.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ =>
        Shape.Hom ρ.1.2 ρ.2) (Input.Map (feed z) (Sock z) (String z)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q38 (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q38 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q38 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty
        (feed z).f) b.R.val) (Sock z).val) (String z).val) (spool z a) (fun i => ⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run
        (q102.run (q106.run i))))))))))))))))⟩, q36 (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run (q106.run i)))))))))⟩, Production.Panel.Sock (q24 (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run
        (q92.run (q100.run (q102.run (q106.run i))))))))))))⟩, q15 (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run (q106.run i)))))))))))))⟩) (fun i => Production.Panel.spool
        (q24 (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run (q106.run i)))))))))))) (q107 i)) q146 q149 :); have q152 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q73 _ g _ (fun i => q71 (q88.run (q92.run (q100.run (q102.run (q106.run i)))))) q150 (Rep.reidx q151 q106) :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _ q140 _ q152 :);
        have q154 := (@Transfer.Prog.models_push.{2, 0} q106.stage ((_ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) × Shape (Production.frame ρ.1.1.2).g) × Bundle
        (Production.frame ρ.1.1.1.2).C ρ.2) × ℝ) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.1.1.1.2) (Input.Map (feed z) b.R (String z)) (Transfer.Prog.push (@Sigma (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) => Shape
        (Production.frame ρ.1.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) => Shape (Production.frame ρ.1.1.2).g) => @Bundle (Production.frame ρ.1.1.1.2).g (Production.frame ρ.1.1.1.2).C ρ.2) (fun (ρ : @Sigma
        (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) => Shape (Production.frame ρ.1.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) =>
        Production.Panel ρ.1.2 ρ.2) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) => Shape (Production.frame ρ.1.1.2).g) => @Bundle
        (Production.frame ρ.1.1.1.2).g (Production.frame ρ.1.1.1.2).C ρ.2) => Real) (fixed Real) (Transfer.Prog.push (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) => Shape
        (Production.frame ρ.1.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) => Shape (Production.frame ρ.1.1.2).g) => @Bundle (Production.frame ρ.1.1.1.2).g (Production.frame ρ.1.1.1.2).C ρ.2) (Pool z (@R z b))
        (Transfer.Prog.push (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) => Shape (Production.frame ρ.1.1.2).g) (Input.shapes (feed z)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2)
        (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v z.r)))) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active
        (Playhouse.input z.toPlayhouse z.v) a) (String z))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) =>
        Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q27) fun
        (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun
        (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2
        (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) =>
        Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat
        (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q28) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q29)) (@Subtype.val
        (NSA.Obj.El (Input.shapes (feed z))) (fun (a : NSA.Obj.El (Input.shapes (feed z))) => Input.Active (feed z) a) (@R z b))) (@x z b)) (@HMul.hMul (Hy Real) (NSA.Obj.El (fixed Real)) (Hy Real) (@instHMul (Hy Real)
        (@instMulHy Real Real.instMul)) (@hnatCast Real Real.instNatCast (Playhouse.n z.toPlayhouse)) (@HSub.hSub (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (@instHSub (NSA.Obj.El (fixed Real))
        (@instSubHy Real Real.instSub)) (@Advert.width z.toPlayhouse f a) (Playhouse.fold z.toPlayhouse)))) (Knobs.Arr.comp (spool z a) g) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run
        (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run (q106.run i)))))))))))))))⟩, q15 (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run (q106.run i)))))))))))))⟩, q24
        (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run (q106.run i)))))))))))⟩, q36 (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run (q106.run i)))))))))⟩, q45 (q47.run
        (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run (q106.run i))))))))⟩, Nat.cast (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run
        (q106.run i)))))))))))))))).dial.n * (Flyer.span (q93 (q100.run (q102.run (q106.run i)))) (q107 i) - Scenery.fold (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run
        (q100.run (q102.run (q106.run i)))))))))))))))).toScenery)⟩) (fun i => Production.Panel.spool (q24 (q30.run (q35.run (q44.run (q47.run (q52.run (q70.run (q88.run (q92.run (q100.run (q102.run (q106.run i)))))))))))) (q107 i) ∘ₗ q71
        (q88.run (q92.run (q100.run (q102.run (q106.run i)))))) q139 (Transfer.Prog.rep_read _ _ _ _ _ q140 _ q152) :); have q155 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Panel.Tight ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q154 :);
        have q159 := (fun (q156 : ShelfModel.Sample) => have q157 := (q89 (q92.run (q100.run (q102.run (q106.run q156)))) :); (@q0 _ _ _ _ _ _ _ q157 _ (q101 (q102.run (q106.run q156))) (q103 (q106.run q156)) (q107 q156) :) :);
        have q160 := (Transfer.finish (Tight b q138 (Knobs.Arr.comp (spool z a) g)) _ q155 q159 :); (Transfer.doneBase q106.stage _ q160 :) :); (Transfer.discharge _ _ (Playhouse.Path q5) _ _ q105 q161 :) :);
        (Transfer.dischargeProof _ _ _ t _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ q95 q100))) q163 :) :);
        (Transfer.dischargeProof _ _ _ p _ q99 q165 :) :); (Transfer.discharge _ _ (Playhouse.Adverts q5) _ _ q91 q166 :) :); (Transfer.dischargeProof _ _ _ pr _ q87 q168 :) :); (Transfer.discharge _ _ q73 _ _ q69 q169 :) :);
        (Transfer.discharge _ _ (Playhouse.Tickets q5) _ _ q51 q170 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q45 q45 q46 q46) q172 :) :); (Transfer.discharge _ _ (Pool z b.R) _ _ q43 q174 :) :);
        (Transfer.discharge _ _ q38 _ _ q34 q175 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q24 q24 q25 q25) q176 :) :); (Transfer.discharge _ _ _ _ _ q22 q178 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ q17 _ _ _ q15 q15 q16 q16) q179 :) :); (Transfer.discharge _ _ q17 _ _ q13 q181 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q182 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q184 :)
      exact Transfer.doneClose _ _ q186); clear k g f pr p a h le t; intro P S F capture x k g pr f p t a); exact (F.released_blend pr p t a).range

set_option maxHeartbeats 4000000 in
lemma tight_diff {w f g} (low : w ≤ 5 * z.loud) (h : b.Tight w f) (k : b.Tight w g) :
    b.Tight (w+1) (f-g) ∧ b.dye (f-g) = b.dye f - b.dye g := by
  have t := z.loud_fits (w := w+1) (by (set_option backward.isDefEq.respectTransparency false in
                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
                                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                        let q6 := (Playhouse.high z.toPlayhouse).toSettings
                                        let q7 := Scale.v q6.G
                                        let q8 := Tropic.Step.one q5
                                        have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q7 (hnatCast q6.T) q8) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q6))
                                        have q11 := fun (q3 : (Tropic.Good q5 false false (hnatCast q6.T ^ 4) :)) => have q10 := (@Iff.mp (Tropic.Good q5 false false (hnatCast q6.T ^ 4) :) (Tropic.Good q5 false false (hnatCast q6.T))
                                          (@Tropic.Step.pow_zero_link q5 _ _ 3 rfl) q3 :); (Tropic.Step.cmp_z _ _ _ _ q9 q10 :)
                                        let q12 : (Hy ℝ) := hnatCast (Playhouse.n z.toPlayhouse)
                                        let q13 := Playhouse.bar z.toPlayhouse ^ 2
                                        let q14 := Playhouse.master z.toPlayhouse * q12
                                        have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
                                        have q16 := Tropic.spot_intro q5 (({ base := 33, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => hnatCast q6.T ^ 4) (Tropic.fork q5 1 (fun h => q12) fun h => q8))
                                                                               (Tropic.fork q5 3 (fun h => q6.bar) (Tropic.fork q5 4 (fun h => q13) fun h => q14))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => hnatCast q6.T)
                                          (Tropic.fork q5 7 (fun h => w) fun h => w + 1)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => 6 * loud z) fun h => Tropic.Op.sub q5 (w + 1) (6 * loud z)) (Tropic.fork q5 11 (fun h => 5 * loud z)
                                          fun h => Tropic.Op.sub q5 w (5 * loud z)))) } : (Tropic.Basis q5)) :) 2 q8 33 rfl rfl
                                        have q17 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.ofOne _ _ _ q16)
                                        have q18 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q6.u) q6.bar q8) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q6))
                                        have q19 := Tropic.spot_intro q5 (({ base := 33, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => hnatCast q6.T ^ 4) (Tropic.fork q5 1 (fun h => q12) fun h => q8))
                                                                               (Tropic.fork q5 3 (fun h => q6.bar) (Tropic.fork q5 4 (fun h => q13) fun h => q14))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => hnatCast q6.T)
                                          (Tropic.fork q5 7 (fun h => w) fun h => w + 1)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => 6 * loud z) fun h => Tropic.Op.sub q5 (w + 1) (6 * loud z)) (Tropic.fork q5 11 (fun h => 5 * loud z)
                                          fun h => Tropic.Op.sub q5 w (5 * loud z)))) } : (Tropic.Basis q5)) :) 3 q6.bar 33 rfl rfl
                                        have q20 := Tropic.spot_intro q5 (({ base := 33, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => hnatCast q6.T ^ 4) (Tropic.fork q5 1 (fun h => q12) fun h => q8))
                                                                               (Tropic.fork q5 3 (fun h => q6.bar) (Tropic.fork q5 4 (fun h => q13) fun h => q14))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => hnatCast q6.T)
                                          (Tropic.fork q5 7 (fun h => w) fun h => w + 1)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => 6 * loud z) fun h => Tropic.Op.sub q5 (w + 1) (6 * loud z)) (Tropic.fork q5 11 (fun h => 5 * loud z)
                                          fun h => Tropic.Op.sub q5 w (5 * loud z)))) } : (Tropic.Basis q5)) :) 4 q13 33 rfl rfl
                                        have q21 := Tropic.Mag.ofPow _ _ _ _ q19 _ _ q20 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13) (Tropic.Step.cmp_z _ _ _ _ q18)
                                        have q22 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q21)
                                        have q25 := fun (q23 : Tropic.Good q5 false false q13) => Tropic.Step.cmp_z _ _ _ _ q18 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q13 1 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13)) q23)
                                        have q26 := @Iff.mp _ (¬Tropic.Cmp q5 q7 q12 (hnatCast q6.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q6))
                                        have q27 := Tropic.Step.prod_nz q5 q13 q12 q14 rfl q25 (Tropic.Step.cmp_z _ _ _ _ q26)
                                        have q28 := Tropic.Mag.ofMul _ _ _ _ q20 _ _ (@Tropic.spot_intro q5 _ 1 q12 33 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 q14 33 rfl rfl) rfl q27
                                        have q29 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q28)
                                        have q30 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q17 5) _ (Tropic.Mag.plus _ _ _ _ q22 _ q29)
                                        have q31 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                        have q32 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 50) q8) (@Iff.refl _) q31
                                        have q33 := Tropic.Step.cmp_link q5 (Scale.v (EjS 50)) (Ej 50) q8 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q32)
                                        have q34 := Tropic.Mag.strong _ _ q7 _ _ _ q16 _ _ q19 q18 q33
                                        have q35 := Tropic.spot_intro q5 (({ base := 33, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => hnatCast q6.T ^ 4) (Tropic.fork q5 1 (fun h => q12) fun h => q8))
                                                                               (Tropic.fork q5 3 (fun h => q6.bar) (Tropic.fork q5 4 (fun h => q13) fun h => q14))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => hnatCast q6.T)
                                          (Tropic.fork q5 7 (fun h => w) fun h => w + 1)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => 6 * loud z) fun h => Tropic.Op.sub q5 (w + 1) (6 * loud z)) (Tropic.fork q5 11 (fun h => 5 * loud z)
                                          fun h => Tropic.Op.sub q5 w (5 * loud z)))) } : (Tropic.Basis q5)) :) 6 (hnatCast q6.T) 33 rfl rfl
                                        have q36 := Tropic.spot_intro q5 (({ base := 33, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => hnatCast q6.T ^ 4) (Tropic.fork q5 1 (fun h => q12) fun h => q8))
                                                                               (Tropic.fork q5 3 (fun h => q6.bar) (Tropic.fork q5 4 (fun h => q13) fun h => q14))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => hnatCast q6.T)
                                          (Tropic.fork q5 7 (fun h => w) fun h => w + 1)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => 6 * loud z) fun h => Tropic.Op.sub q5 (w + 1) (6 * loud z)) (Tropic.fork q5 11 (fun h => 5 * loud z)
                                          fun h => Tropic.Op.sub q5 w (5 * loud z)))) } : (Tropic.Basis q5)) :) 0 ((hnatCast q6.T ^ 4 : (NSA.Obj.El (fixed ℝ))) :) 33 rfl rfl
                                        have q37 := @Eq.refl (NSA.Obj.El (fixed ℝ)) ((hnatCast q6.T ^ 4 : (NSA.Obj.El (fixed ℝ))) :)
                                        have q38 := Tropic.Mag.ofPow _ _ _ _ q35 _ _ q36 _ q37 (Tropic.Step.cmp_z _ _ _ _ q9)
                                        have q39 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q38)
                                        have q40 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q34 2) _ q39
                                        have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ w _ (@Tropic.spot_intro q5 _ 7 w 33 rfl rfl) q8 _ q16 _ _ (@Tropic.spot_intro q5 _ 8 _ 33 rfl rfl) rfl) _ (@Tropic.Lin.rscale q5 _ _ _
                                          (@Tropic.spot_intro q5 _ 9 _ 33 rfl rfl) q14 _ (@Tropic.spot_intro q5 _ 5 q14 33 rfl rfl) 1 6 (@Tropic.Op.scaleMul q5 _ q14 _ 1 6 rfl (@Tropic.Op.castRow q5 6)))
                                        have q43 := Tropic.Op.scaleMul q5 5 q14 (5 * loud z) 1 5 rfl (Tropic.Op.castRow q5 5)
                                        have q44 := Tropic.spot_intro q5 (({ base := 33, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => hnatCast q6.T ^ 4) (Tropic.fork q5 1 (fun h => q12) fun h => q8))
                                                                               (Tropic.fork q5 3 (fun h => q6.bar) (Tropic.fork q5 4 (fun h => q13) fun h => q14))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => hnatCast q6.T)
                                          (Tropic.fork q5 7 (fun h => w) fun h => w + 1)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => 6 * loud z) fun h => Tropic.Op.sub q5 (w + 1) (6 * loud z)) (Tropic.fork q5 11 (fun h => 5 * loud z)
                                          fun h => Tropic.Op.sub q5 w (5 * loud z)))) } : (Tropic.Basis q5)) :) 11 (5 * loud z) 33 rfl rfl
                                        have q45 := Tropic.spot_intro q5 (({ base := 33, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => hnatCast q6.T ^ 4) (Tropic.fork q5 1 (fun h => q12) fun h => q8))
                                                                               (Tropic.fork q5 3 (fun h => q6.bar) (Tropic.fork q5 4 (fun h => q13) fun h => q14))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => hnatCast q6.T)
                                          (Tropic.fork q5 7 (fun h => w) fun h => w + 1)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => 6 * loud z) fun h => Tropic.Op.sub q5 (w + 1) (6 * loud z)) (Tropic.fork q5 11 (fun h => 5 * loud z)
                                          fun h => Tropic.Op.sub q5 w (5 * loud z)))) } : (Tropic.Basis q5)) :) 5 q14 33 rfl rfl
                                        have q46 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q44 _ _ q45 _ _ q43)
                                        have q47 := Tropic.Lin.rzPlus _ _ _ q46 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 12 _ 33 rfl rfl) _ _ q44 w _ (@Tropic.spot_intro q5 _ 7 w 33 rfl rfl) (@Tropic.Op.subRow q5 w _))
                                        have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 10 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 9 _ 33 rfl rfl) _ _
                                          (@Tropic.spot_intro q5 _ 8 _ 33 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ q47
                                        have q49 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q42 _ q48)
                                        have q54 := Tropic.spot_intro q5 (({ base := 33, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => hnatCast q6.T ^ 4) (Tropic.fork q5 1 (fun h => q12) fun h => q8))
                                                                               (Tropic.fork q5 3 (fun h => q6.bar) (Tropic.fork q5 4 (fun h => q13) fun h => q14))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => hnatCast q6.T)
                                          (Tropic.fork q5 7 (fun h => w) fun h => w + 1)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => 6 * loud z) fun h => Tropic.Op.sub q5 (w + 1) (6 * loud z)) (Tropic.fork q5 11 (fun h => 5 * loud z)
                                          fun h => Tropic.Op.sub q5 w (5 * loud z)))) } : (Tropic.Basis q5)) :) 10 (Tropic.Op.sub q5 (w + 1) (6 * loud z)) 33 rfl rfl
                                        have q56 := Tropic.spot_intro q5 (({ base := 33, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => hnatCast q6.T ^ 4) (Tropic.fork q5 1 (fun h => q12) fun h => q8))
                                                                               (Tropic.fork q5 3 (fun h => q6.bar) (Tropic.fork q5 4 (fun h => q13) fun h => q14))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => hnatCast q6.T)
                                          (Tropic.fork q5 7 (fun h => w) fun h => w + 1)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => 6 * loud z) fun h => Tropic.Op.sub q5 (w + 1) (6 * loud z)) (Tropic.fork q5 11 (fun h => 5 * loud z)
                                          fun h => Tropic.Op.sub q5 w (5 * loud z)))) } : (Tropic.Basis q5)) :) 12 (Tropic.Op.sub q5 w (5 * loud z)) 33 rfl rfl
                                        have q57 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 w (5 * loud z))) (Tropic.Op.leSub q5 w (5 * loud z)) low
                                        have q62 := fun (q60 : ¬Tropic.Good q5 true false q12) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast q6.n) 0) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q12) (@And.left _ _
                                          (@Settings.on_n q6)) (Tropic.Step.sign_cover _ _ q60)
                                        have q63 := Tropic.Step.prod_sign q5 q13 q12 q14 rfl false false (@Tropic.Step.pow_even q5 _ q13 1 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13)) (Classical.byContradiction q62)
                                        have q65 := fun (q59 : Tropic.Good q5 true true q14) => Tropic.Step.prod_nz q5 q13 q12 q14 rfl q25 (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Step.sign_zero _ _ q63 q59)
                                        have q71 := Tropic.spot_intro q5 (({ base := 33, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => hnatCast q6.T ^ 4) (Tropic.fork q5 1 (fun h => q12) fun h => q8))
                                                                               (Tropic.fork q5 3 (fun h => q6.bar) (Tropic.fork q5 4 (fun h => q13) fun h => q14))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => hnatCast q6.T)
                                          (Tropic.fork q5 7 (fun h => w) fun h => w + 1)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => 6 * loud z) fun h => Tropic.Op.sub q5 (w + 1) (6 * loud z)) (Tropic.fork q5 11 (fun h => 5 * loud z)
                                          fun h => Tropic.Op.sub q5 w (5 * loud z)))) } : (Tropic.Basis q5)) :) 1 q12 33 rfl rfl
                                        have q72 := Tropic.checked q5 (({ base := 33, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => hnatCast q6.T ^ 4) (Tropic.fork q5 1 (fun h => q12) fun h => q8)) (Tropic.fork q5 3
                                                                            (fun h => q6.bar) (Tropic.fork q5 4 (fun h => q13) fun h => q14))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => hnatCast q6.T) (Tropic.fork q5 7 (fun h => w)
                                          fun h => w + 1)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => 6 * loud z) fun h => Tropic.Op.sub q5 (w + 1) (6 * loud z)) (Tropic.fork q5 11 (fun h => 5 * loud z) fun h => Tropic.Op.sub q5 w
                                          (5 * loud z)))) } : (Tropic.Basis q5)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 2)) 5) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 3)) 2)
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 33 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 33 2)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 6)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))))) (Tropic.Pack.plus
                                          (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 33 5)))))))) 33 rfl rfl
                                        have q74 := fun (q1 : ¬w + 1 ≤ 6 * loud z) => have q53 := (fun (q51 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 (w + 1) (6 * loud z))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ _)
                                          (@Tropic.Step.sign_cover q5 _ q51)) :); have q55 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q54 (Classical.byContradiction q53) :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                          (Nat.pow 33 10)) q55 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q56 q57) :); have q67 := (fun (q41 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q14 q8) =>
                                          have q50 := (Tropic.Lin.plus _ _ _ _ _ q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q16 q41) :); (Tropic.Lin.finish q5
                                          (({ base := 33, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => hnatCast q6.T ^ 4) (Tropic.fork q5 1 (fun h => q12) fun h => q8)) (Tropic.fork q5 3 (fun h => q6.bar)
                                                (Tropic.fork q5 4 (fun h => q13) fun h => q14))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => hnatCast q6.T) (Tropic.fork q5 7 (fun h => w) fun h => w + 1)) (Tropic.fork q5 10
                                          (Tropic.fork q5 9 (fun h => 6 * loud z) fun h => Tropic.Op.sub q5 (w + 1) (6 * loud z)) (Tropic.fork q5 11 (fun h => 5 * loud z) fun h => Tropic.Op.sub q5 w
                                          (5 * loud z)))) } : (Tropic.Basis q5)) :) true q14 true (Tropic.Pack.spot (Nat.pow 33 5)) (@Tropic.spot_intro q5 _ 5 q14 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))) (Tropic.Pack.plus
                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 5)) 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 5)) 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q58) 0 (@Tropic.checked q5 _ _ 33 rfl rfl) q65 :) :);
                                          have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 5 q14 33 rfl rfl) _ _ q16 (Classical.byContradiction q67) q27 (Tropic.Mag.twoMark q5 q7) :); have q69 := (Tropic.Mag.plus _ _ _ _
                                          (@Tropic.Mag.times q5 _ q7 _ (@Tropic.Mag.strong q5 _ q7 q7 q8 _ q16 _ _ q35 q9 q33) 4) _ q68 :); have q70 := (Tropic.Mag.plus _ _ _ _ q30 _ (Tropic.Mag.plus _ _ _ _ q40 _ q69) :);
                                          have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ q36 _ _ q71 q26 q11 _ q70 q72 :); (Tropic.Mag.finish _ _ q73 :)
                                        exact Classical.byContradiction q74))
  (suffices q0 : ∀ (P : Production) (S : Shape (Production.frame P).g) (F : Production.Panel P S) (capture : Shape (Production.frame P).g) (x : Bundle
     (Production.frame P).C capture) {w : ℝ} {f : Shape.Hom capture S}, Production.Panel.Tight F x w f → ∀ {g : Shape.Hom capture S}, Production.Panel.Tight F x w g → 2 * Real.exp (w + 1) < 2 ^ P.dial.k → Production.Panel.Tight F x (w + 1)
     (f - g) ∧ Production.Panel.dye x F (f - g) = Production.Panel.dye x F f - Production.Panel.dye x F g from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Production
      let q7 := (Playhouse.showing z.toPlayhouse z.v).p
      let q10 := fixed Frame
      let q16 := Input.shapes (Playhouse.input z.toPlayhouse z.v)
      let q25 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
        (Production.frame ρ.2).g) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v z.r).val)
      have q26 := thePanel._proof_3 z.toPlayhouse z.v
      have q27 := piPresent z.toPlayhouse z.v
      have q28 := thePanel._proof_6 z.toPlayhouse z.v
      let q37 := Input.shapes (feed z)
      let q61 := Input.Map (feed z) b.R (String z)
      have q101 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q116 := Input.instSubElMap._proof_1 (feed z) b.R (String z) f g
      have q128 := @Swab._proof_2 z
      have q129 := @Swab._proof_5 z
      have q130 := @Swab._proof_6 z
      have q134 := Wire.instSub._proof_1 (Swab b) (dye b f) (dye b g)
      have q168 := fun (q1 : ShelfModel.Stage) => have q166 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q164 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q7 _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 q7) _ q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((Playhouse.input z.toPlayhouse z.v).f) _ (fun i => Production.frame (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) q9 :);
        have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q11 :); have q163 := (fun (q13 : Reidx q5.stage) (q14 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q5.run (q13.run i)))).g) (q15 : Rep q13.stage
        (String z).val q14) => have q161 := (fun (q17 : Reidx q13.stage) (q18 : ∀ (i : ShelfModel.Sample), q14 (q17.run i) = q14 (q17.run i)) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run
        (q13.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q17) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q16 _
        ((Playhouse.wire z.toPlayhouse z.v z.r).val) _ (fun i => q14 (q17.run i)) q19 (@Rep.reidx _ q16 _ _ q14 q15 q17) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Panel ρ.1.2 ρ.2) _ _ q20 :); have q160 := (fun
        (q22 : Reidx q17.stage) (q23 : (i : ShelfModel.Sample) → Production.Panel (q2 (q5.run (q13.run (q17.run (q22.run i))))) (q14 (q17.run (q22.run i)))) (q24 : @Rep (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q5) q13) q17) q22) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v z.r)))) (fun (i : ShelfModel.Sample) => Production.Panel (q2 (@Reidx.run q1 q5 (@Reidx.run
        (@Reidx.stage q1 q5) q13 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q13) q17 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q13) q17) q22 i))))) (q14 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q13) q17
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q13) q17) q22 i)))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) =>
        Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q26) fun
        (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun
        (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2
        (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) =>
        Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat
        (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q27) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q28) q23) =>
        have q158 := (fun (q29 : Reidx q22.stage) (q30 : ∀ (i : ShelfModel.Sample), q23 (q29.run i) = q23 (q29.run i)) => have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q7) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ q7 _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q17) q22) q29)) :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q2 (q5.run (q13.run (q17.run (q22.run (q29.run i))))))) (@Transfer.Prog.models_empty q29.stage) q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Shape ρ.2.g) _ _ q32 :); have q157 := (fun (q34 : Reidx q29.stage) (q35 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q5.run (q13.run (q17.run (q22.run (q29.run (q34.run i)))))))).g) (q36 : Rep q34.stage b.R.val q35) =>
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q7 _ (fun i => q2 (q5.run (q13.run (q17.run (q22.run (q29.run (q34.run i))))))) (@Transfer.Prog.models_empty q34.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q17) q22) q29) q34) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q7) _ q38 :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q2 (q5.run (q13.run (q17.run (q22.run (q29.run (q34.run i)))))))) (@Transfer.Prog.models_empty q34.stage) q39 :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q37 _ b.R.val _ q35 q40 q36 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q41 :); have q55 := (Rep.reidx (@Rep.reidx _ q16 _ _ _
        (@Rep.reidx _ q16 _ _ _ (@Rep.reidx _ q16 _ _ q14 q15 q17) q22) q29) q34 :); have q156 := (fun (q43 : Reidx q34.stage) (q44 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q5.run (q13.run (q17.run (q22.run (q29.run
        (q34.run (q43.run i))))))))).C (q35 (q43.run i))) (q45 : Rep q43.stage b.x q44) => have q50 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q13) q17) q22) q29) q34) q43 :); have q154 := (fun (q46 : Reidx q43.stage) (q47 : ∀ (i : ShelfModel.Sample), q44 (q46.run i) = q44 (q46.run i)) => have q51 := (Transfer.Prog.models_push _ (fun ρ =>
        Production) q4 _ q7 _ (fun i => q2 (q5.run (q13.run (q17.run (q22.run (q29.run (q34.run (q43.run (q46.run i))))))))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx q50 q46) :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 q7) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q2 (q5.run (q13.run (q17.run (q22.run (q29.run (q34.run (q43.run (q46.run i))))))))))
        (@Transfer.Prog.models_empty q46.stage) q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q37 _ b.R.val _ (fun i => q35 (q43.run (q46.run i))) q53 (@Rep.reidx _ q37 _ _ _
        (@Rep.reidx _ q37 _ _ q35 q36 q43) q46) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q37 _ ((String z).val) _ (fun i => q14 (q17.run (q22.run (q29.run (q34.run (q43.run (q46.run i))))))) q54 (Rep.reidx
        (Rep.reidx q55 q43) q46) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q56 :); have q62 := (Rep.reidx (@Rep.reidx _ q25 _ _ _ (@Rep.reidx _ q25 _ _ _
        (@Rep.reidx _ q25 _ _ q23 q24 q29) q34) q43) q46 :); have q152 := (fun (q48 : ShelfModel.Sample → ℝ) (q49 : Rep q46.stage w q48) => have q151 := (fun (q58 : Reidx q46.stage) (q59 : (i : ShelfModel.Sample) → Shape.Hom (q35 (q43.run
        (q46.run (q58.run i)))) (q14 (q17.run (q22.run (q29.run (q34.run (q43.run (q46.run (q58.run i))))))))) (q60 : Rep q58.stage f q59) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run
        (q13.run (q17.run (q22.run (q29.run (q34.run (q43.run (q46.run (q58.run i)))))))))) (@Transfer.Prog.models_empty q58.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q50 q46) q58) :); have q64 := (Rep.reidx (Rep.reidx
        (Rep.reidx q55 q43) q46) q58 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q16 _ ((String z).val) _ (fun i => q14 (q17.run (q22.run (q29.run (q34.run (q43.run (q46.run
        (q58.run i)))))))) q63 q64 :); have q66 := (Rep.reidx q62 q58 :); have q67 := (@Transfer.Prog.models_push.{2, 1} q58.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ =>
        Production.Panel ρ.1.2 ρ.2) q25 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) (String z).val)
        (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2)
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q26) fun
        (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun
        (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2
        (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) =>
        Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat
        (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q27) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q28) (fun i =>
        ⟨⟨PUnit.unit, q2 (q5.run (q13.run (q17.run (q22.run (q29.run (q34.run (q43.run (q46.run (q58.run i)))))))))⟩, q14 (q17.run (q22.run (q29.run (q34.run (q43.run (q46.run (q58.run i)))))))⟩) (fun i => q23 (q29.run (q34.run (q43.run
        (q46.run (q58.run i)))))) q65 (Rep.reidx q62 q58) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.2).g) q37 _ b.R.val _ (fun i => q35 (q43.run (q46.run (q58.run i)))) q67 (@Rep.reidx _ q37 _ _ _
        (@Rep.reidx _ q37 _ _ _ (@Rep.reidx _ q37 _ _ q35 q36 q43) q46) q58) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q44 (q46.run (q58.run i))) q68
        (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x q44 q45 q46) q58) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ w _ (fun i => q48 (q58.run i)) q69 (Rep.reidx q49 q58) :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.1.1.1.2) q61 _ f _ q59 q70 q60 :); have q72 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Panel.Tight ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q71 :);
        have q150 := (fun (q73 : Reidx q58.stage) (q74 : ∀ (i : ShelfModel.Sample), Production.Panel.Tight (q23 (q29.run (q34.run (q43.run (q46.run (q58.run (q73.run i))))))) (q44 (q46.run (q58.run (q73.run i)))) (q48 (q58.run (q73.run i)))
        (q59 (q73.run i))) => have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q7) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q7 _ _ (@Transfer.Prog.models_empty q73.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (Rep.reidx q50 q46) q58) q73)) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q2 (q5.run (q13.run (q17.run (q22.run (q29.run (q34.run (q43.run
        (q46.run (q58.run (q73.run i)))))))))))) (@Transfer.Prog.models_empty q73.stage) q75 :); have q77 := (Rep.reidx (@Rep.reidx _ q37 _ _ _ (@Rep.reidx _ q37 _ _ _ (@Rep.reidx _ q37 _ _ q35 q36 q43) q46) q58) q73 :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q37 _ b.R.val _ (fun i => q35 (q43.run (q46.run (q58.run (q73.run i))))) q76 q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q37 _
        ((String z).val) _ (fun i => q14 (q17.run (q22.run (q29.run (q34.run (q43.run (q46.run (q58.run (q73.run i))))))))) q78 (@Rep.reidx _ q16 _ _ _ q64 q73) :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Shape.Hom ρ.1.2 ρ.2) _ _ q79 :); have q149 := (fun (q81 : Reidx q73.stage) (q82 : (i : ShelfModel.Sample) → Shape.Hom (q35 (q43.run (q46.run (q58.run (q73.run (q81.run i)))))) (q14 (q17.run (q22.run (q29.run (q34.run (q43.run
        (q46.run (q58.run (q73.run (q81.run i))))))))))) (q83 : Rep q81.stage g q82) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q13.run (q17.run (q22.run (q29.run (q34.run (q43.run
        (q46.run (q58.run (q73.run (q81.run i)))))))))))) (@Transfer.Prog.models_empty q81.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q50 q46) q58) q73) q81) :);
        have q85 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q16 _ ((String z).val) _ (fun i => q14 (q17.run (q22.run (q29.run (q34.run (q43.run (q46.run (q58.run (q73.run (q81.run i)))))))))) q84
        (@Rep.reidx _ q16 _ _ _ (@Rep.reidx _ q16 _ _ _ q64 q73) q81) :); have q86 := (Rep.reidx (@Rep.reidx _ q25 _ _ _ q66 q73) q81 :); have q87 := (@Transfer.Prog.models_push.{2, 1} q81.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) q25 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q16 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Production) q4 Transfer.Prog.empty z.p) (String z).val) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) =>
        Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q26) fun
        (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun
        (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2
        (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) =>
        Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat
        (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q27) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q28) (fun i =>
        ⟨⟨PUnit.unit, q2 (q5.run (q13.run (q17.run (q22.run (q29.run (q34.run (q43.run (q46.run (q58.run (q73.run (q81.run i)))))))))))⟩, q14 (q17.run (q22.run (q29.run (q34.run (q43.run (q46.run (q58.run (q73.run (q81.run i)))))))))⟩)
        (fun i => q23 (q29.run (q34.run (q43.run (q46.run (q58.run (q73.run (q81.run i)))))))) q85 (Rep.reidx (@Rep.reidx _ q25 _ _ _ q66 q73) q81) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Shape
        (Production.frame ρ.1.1.2).g) q37 _ b.R.val _ (fun i => q35 (q43.run (q46.run (q58.run (q73.run (q81.run i)))))) q87 (@Rep.reidx _ q37 _ _ _ q77 q81) :); have q89 := (Rep.reidx (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _
        (@Rep.reidx _ _ _ b.x q44 q45 q46) q58) q73) q81 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q44 (q46.run (q58.run (q73.run
        (q81.run i))))) q88 q89 :); have q91 := (Rep.reidx (Rep.reidx (Rep.reidx q49 q58) q73) q81 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ w _ (fun i => q48 (q58.run (q73.run (q81.run i)))) q90 q91 :);
        have q93 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.1.1.1.2) q61 _ g _ q82 q92 q83 :); have q94 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Panel.Tight ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q93 :);
        have q148 := (fun (q95 : Reidx q81.stage) (q96 : ∀ (i : ShelfModel.Sample), Production.Panel.Tight (q23 (q29.run (q34.run (q43.run (q46.run (q58.run (q73.run (q81.run (q95.run i))))))))) (q44 (q46.run (q58.run (q73.run (q81.run
        (q95.run i)))))) (q48 (q58.run (q73.run (q81.run (q95.run i))))) (q82 (q95.run i))) => have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd w 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ w _ _ (@Transfer.Prog.models_empty q95.stage) (@Rep.reidx _ _ _ w _ q91 q95)) (@Transfer.tr_std _ ℝ _)) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (w + 1) _
        (fun i => q48 (q58.run (q73.run (q81.run (q95.run i)))) + 1) (@Transfer.Prog.models_empty q95.stage) q97 :); have q99 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (Rep.reidx q50 q46) q58) q73) q81) q95 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q13.run (q17.run (q22.run (q29.run (q34.run (q43.run (q46.run (q58.run (q73.run (q81.run
        (q95.run i))))))))))))) q98 q99 :); have q102 := (Transfer.Prog.tr_readProp _ ((fun ρ => 2 * Real.exp ρ.1.2 < 2 ^ ρ.2.dial.k : ((_ : (_ : PUnit.{1}) × ℝ) × Production → Prop)) :) _ _ q100 :); have q147 := (fun
        (q103 : Reidx q95.stage) (q104 : (∀ (i : ShelfModel.Sample), 2 * Real.exp (q48 (q58.run (q73.run (q81.run (q95.run (q103.run i))))) + 1) < 2 ^ (q2 (q5.run (q13.run (q17.run (q22.run (q29.run (q34.run (q43.run (q46.run (q58.run
        (q73.run (q81.run (q95.run (q103.run i)))))))))))))).dial.k :)) => have q105 := (Rep.reidx (@Rep.reidx _ q16 _ _ _ (@Rep.reidx _ q16 _ _ _ (@Rep.reidx _ q16 _ _ _ q64 q73) q81) q95) q103 :); have q106 := (Transfer.Prog.models_push _
        (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q13.run (q17.run (q22.run (q29.run (q34.run (q43.run (q46.run (q58.run (q73.run (q81.run (q95.run (q103.run i)))))))))))))) (@Transfer.Prog.models_empty q103.stage)
        (@Rep.reidx _ q4 _ _ _ q99 q103) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q16 _ ((String z).val) _ (fun i => q14 (q17.run (q22.run (q29.run (q34.run (q43.run (q46.run (q58.run (q73.run
        (q81.run (q95.run (q103.run i)))))))))))) q106 q105 :); have q108 := (Rep.reidx (@Rep.reidx _ q25 _ _ _ q86 q95) q103 :); have q109 := (@Transfer.Prog.models_push.{2, 1} q103.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) q25 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q16 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Production) q4 Transfer.Prog.empty z.p) (String z).val) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) =>
        Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q26) fun
        (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun
        (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2
        (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) =>
        Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat
        (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q27) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q28) (fun i =>
        ⟨⟨PUnit.unit, q2 (q5.run (q13.run (q17.run (q22.run (q29.run (q34.run (q43.run (q46.run (q58.run (q73.run (q81.run (q95.run (q103.run i)))))))))))))⟩, q14 (q17.run (q22.run (q29.run (q34.run (q43.run (q46.run (q58.run (q73.run
        (q81.run (q95.run (q103.run i)))))))))))⟩) (fun i => q23 (q29.run (q34.run (q43.run (q46.run (q58.run (q73.run (q81.run (q95.run (q103.run i)))))))))) q107 (Rep.reidx (@Rep.reidx _ q25 _ _ _ q86 q95) q103) :);
        have q110 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.2).g) q37 _ b.R.val _ (fun i => q35 (q43.run (q46.run (q58.run (q73.run (q81.run (q95.run (q103.run i)))))))) q109 (@Rep.reidx _ q37 _ _ _
        (@Rep.reidx _ q37 _ _ _ (@Rep.reidx _ q37 _ _ _ q77 q81) q95) q103) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q44 (q46.run (q58.run (q73.run
        (q81.run (q95.run (q103.run i))))))) q110 (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _ q89 q95) q103) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ w _ (fun i => q48 (q58.run (q73.run (q81.run (q95.run
        (q103.run i)))))) (@Transfer.Prog.models_empty q103.stage) (@Rep.reidx _ _ _ w _ (@Rep.reidx _ _ _ w _ q91 q95) q103) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q112
        (@Transfer.tr_std q103.stage ℝ 1) :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd w 1) _ q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (w + 1) _ (fun i => q48
        (q58.run (q73.run (q81.run (q95.run (q103.run i))))) + 1) q111 q114 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q2 (q5.run (q13.run (q17.run (q22.run (q29.run
        (q34.run (q43.run (q46.run (q58.run (q73.run (q81.run (q95.run (q103.run i))))))))))))))) (@Transfer.Prog.models_empty q103.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q10 (frameOf._proof_1 q7) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ q7 _ _ (@Transfer.Prog.models_empty q103.stage) (@Rep.reidx _ q4 _ _ _ q99 q103))) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q37 _ b.R.val _ (fun i => q35 (q43.run (q46.run (q58.run
        (q73.run (q81.run (q95.run (q103.run i)))))))) q117 (@Rep.reidx _ q37 _ _ _ (@Rep.reidx _ q37 _ _ _ (@Rep.reidx _ q37 _ _ _ q77 q81) q95) q103) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q37 _
        ((String z).val) _ (fun i => q14 (q17.run (q22.run (q29.run (q34.run (q43.run (q46.run (q58.run (q73.run (q81.run (q95.run (q103.run i)))))))))))) q118 q105 :); have q120 := (Rep.reidx (@Rep.reidx _ q61 _ f _ (@Rep.reidx _ q61 _ f _
        (@Rep.reidx _ q61 _ f q59 q60 q73) q81) q95) q103 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) q61 _ f _ (fun i => q59 (q73.run (q81.run (q95.run (q103.run i))))) q119 q120 :);
        have q122 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q61 _ g _ (fun i => q82 (q95.run (q103.run i))) q121 (@Rep.reidx _ q61 _ g _ (@Rep.reidx _ q61 _ g q82 q83 q95) q103) :);
        have q123 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.1.1.1.2) q61 _ (f - g) _ (fun i => q59 (q73.run (q81.run (q95.run (q103.run i)))) - q82 (q95.run (q103.run i))) q115
        (Transfer.Prog.rep_read _ _ _ _ _ q116 _ q122) :); have q124 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Panel.Tight ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Shape
        (Production.frame ρ.2).g) q37 _ b.R.val _ (fun i => q35 (q43.run (q46.run (q58.run (q73.run (q81.run (q95.run (q103.run i)))))))) q106 (@Rep.reidx _ q37 _ _ _ (@Rep.reidx _ q37 _ _ _ (@Rep.reidx _ q37 _ _ _ q77 q81) q95) q103) :);
        have q126 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q44 (q46.run (q58.run (q73.run (q81.run (q95.run (q103.run i))))))) q125 (@Rep.reidx _ _ _ b.x _
        (@Rep.reidx _ _ _ b.x _ q89 q95) q103) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.2).g) q16 _ ((String z).val) _ (fun i => q14 (q17.run (q22.run (q29.run (q34.run (q43.run (q46.run (q58.run
        (q73.run (q81.run (q95.run (q103.run i)))))))))))) q126 q105 :); have q131 := (@Transfer.Prog.models_push.{2, 1} q103.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle
        (Production.frame ρ.1.2).C ρ.2) × Shape (Production.frame ρ.1.1.2).g) (fun ρ => Production.Panel ρ.1.1.1.2 ρ.2) q25 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle
        (Production.frame ρ.1.2).C ρ.2) (fun ρ => Shape (Production.frame ρ.1.1.2).g) q16 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2)
        (Pool z b.R) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q37 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) b.R.val) b.x) (String z).val)
        (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2)
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q128) fun
        (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun
        (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2
        (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) =>
        Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat
        (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q129) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q130) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q13.run (q17.run (q22.run (q29.run (q34.run (q43.run (q46.run (q58.run (q73.run (q81.run (q95.run (q103.run i)))))))))))))⟩, q35 (q43.run (q46.run (q58.run (q73.run (q81.run (q95.run
        (q103.run i)))))))⟩, q44 (q46.run (q58.run (q73.run (q81.run (q95.run (q103.run i))))))⟩, q14 (q17.run (q22.run (q29.run (q34.run (q43.run (q46.run (q58.run (q73.run (q81.run (q95.run (q103.run i)))))))))))⟩) (fun i => q23 (q29.run
        (q34.run (q43.run (q46.run (q58.run (q73.run (q81.run (q95.run (q103.run i)))))))))) q127 q108 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.2) q61 _ (f - g) _ (fun i => q59 (q73.run (q81.run
        (q95.run (q103.run i)))) - q82 (q95.run (q103.run i))) q131 (Transfer.Prog.rep_read _ _ _ _ _ q116 _ q122) :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@dye._proof_1 z b (f - g)) _ q132 :);
        have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (@Swab._proof_7 z b) _ q131 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => StdWire) (fixed StdWire) _ (Swab b) _ (fun i =>
        { G := Production.Panel.Swab (q44 (q46.run (q58.run (q73.run (q81.run (q95.run (q103.run i))))))) (q23 (q29.run (q34.run (q43.run (q46.run (q58.run (q73.run (q81.run (q95.run (q103.run i)))))))))), group := Pi.addCommGroup })
        (@Transfer.Prog.models_empty q103.stage) q135 :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (@dye._proof_1 z b f) _ (@Transfer.Prog.models_push _ _ _ q61 _ f _ _ q131 q120) :);
        have q138 := (@Transfer.Prog.models_push q103.stage ((_ : PUnit.{1}) × StdWire) (fun ρ => ρ.2.G) (Wire.G (Swab b)) (Transfer.Prog.push PUnit.{1} (fun ρ => StdWire) (fixed StdWire) Transfer.Prog.empty (Swab b)) (dye b f) (fun i =>
        ⟨PUnit.unit, { G := Production.Panel.Swab (q44 (q46.run (q58.run (q73.run (q81.run (q95.run (q103.run i))))))) (q23 (q29.run (q34.run (q43.run (q46.run (q58.run (q73.run (q81.run (q95.run
                         (q103.run i)))))))))), group := Pi.addCommGroup }⟩) (fun i => Production.Panel.dye (q44 (q46.run (q58.run (q73.run (q81.run (q95.run (q103.run i))))))) (q23 (q29.run (q34.run (q43.run (q46.run (q58.run (q73.run
        (q81.run (q95.run (q103.run i)))))))))) (q59 (q73.run (q81.run (q95.run (q103.run i)))))) q136 q137 :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _ (@dye._proof_1 z b g) _ (@Transfer.Prog.models_push _ _ _ q61 _ g _ _ q131
        (@Rep.reidx _ q61 _ g _ (@Rep.reidx _ q61 _ g q82 q83 q95) q103)) :); have q140 := (@Transfer.Prog.models_push q103.stage ((ρ : (_ : PUnit.{1}) × StdWire) × ρ.2.G) (fun ρ => ρ.1.2.G) (Wire.G (Swab b)) (Transfer.Prog.push
        ((_ : PUnit.{1}) × StdWire) (fun ρ => ρ.2.G) (Wire.G (Swab b)) (Transfer.Prog.push PUnit.{1} (fun ρ => StdWire) (fixed StdWire) Transfer.Prog.empty (Swab b)) (dye b f)) (dye b g) (fun i =>
        ⟨⟨PUnit.unit, { G := Production.Panel.Swab (q44 (q46.run (q58.run (q73.run (q81.run (q95.run (q103.run i))))))) (q23 (q29.run (q34.run (q43.run (q46.run (q58.run (q73.run (q81.run (q95.run
                          (q103.run i)))))))))), group := Pi.addCommGroup }⟩, Production.Panel.dye (q44 (q46.run (q58.run (q73.run (q81.run (q95.run (q103.run i))))))) (q23 (q29.run (q34.run (q43.run (q46.run (q58.run (q73.run (q81.run
        (q95.run (q103.run i)))))))))) (q59 (q73.run (q81.run (q95.run (q103.run i)))))⟩) (fun i => Production.Panel.dye (q44 (q46.run (q58.run (q73.run (q81.run (q95.run (q103.run i))))))) (q23 (q29.run (q34.run (q43.run (q46.run (q58.run
        (q73.run (q81.run (q95.run (q103.run i)))))))))) (q82 (q95.run (q103.run i)))) q138 q139 :); have q141 := (Transfer.tr_eq _ _ (dye b (f - g)) _ _ _ q133 (Transfer.Prog.rep_read _ _ _ _ _ q134 _ q140) :);
        have q142 := (Transfer.tr_and (Tight b (w + 1) (f - g)) _ _ _ q124 q141 :); have q145 := (fun (q143 : ShelfModel.Sample) => q0 _ _ _ _ _ (q74 (q81.run (q95.run (q103.run q143)))) (q96 (q103.run q143)) (q104 q143) :);
        (Transfer.doneBase q103.stage _ (Transfer.finish _ _ q142 q145) :) :); (Transfer.dischargeProof _ _ _ t _ q102 q147 :) :); (Transfer.dischargeProof _ _ _ k _ q94 q148 :) :); (Transfer.discharge _ _ q61 _ _ q80 q149 :) :);
        (Transfer.dischargeProof _ _ _ h _ q72 q150 :) :); (Transfer.discharge _ _ q61 _ _ q57 q151 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46.stage Type ℝ) q152 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ _ _ _ _ q44 q44 q45 q45) q154 :) :); (Transfer.discharge _ _ (Pool z b.R) _ _ q42 q156 :) :); (Transfer.discharge _ _ q37 _ _ q33 q157 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ _ _ _ _ q23 q23 q24 q24) q158 :) :); (Transfer.discharge _ _ _ _ _ q21 q160 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ q16 _ _ _ q14 q14 q15 q15) q161 :) :);
        (Transfer.discharge _ _ q16 _ _ q12 q163 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q164 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q166 :)
      exact Transfer.doneClose _ _ q168); clear w f g low h k t; intro P S F capture x w f h g k t); exact F.dye_sub h k t

variable [PrismAPI]

/-- Mild readers of the same pin value match in `Dye`. Their difference
 is pin-zero, thus eventually has silent color, and literal color subtraction
 holds by the box bound. -/
lemma paint_match (s) {f g} (h : b.Mild f) (k : b.Mild g)
    (e : z.C.act f b.a = z.C.act g b.a) :
    b.paint s (b.dye f) = b.paint s (b.dye g) := by
  rw [paint_eq, ←(b.tight_diff le_rfl h k).2]
  exact b.dye_soaked s (by simp [ZeroCue,e])

omit [PrismAPI] in
set_option maxHeartbeats 4000000 in
lemma dye_track {u v A f} (ok : z.cfg.Pass u v A) (h : b.Short f) :
    b.Mild ((z.base.track A).comp f) ∧
    b.dye ((z.base.track A).comp f) = b.belt (z.cfg.vert A) (b.dye f) := by
  have lo : z.loud + (NF.ht A + 2*z.cfg.overhead) ≤ 5*z.loud := by
    have h' := ok.covers
    unfold Params.ht at h'
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := (cfg z).toSettings
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 := loud z + (NF.ht A + 2 * Params.overhead (cfg z))
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := (Playhouse.high z.toPlayhouse).toSettings
     let q10 := Tropic.Step.one q8
     have q11 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.sharp) (hnatCast q9.T) q10) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q2))
     have q13 := fun (q6 : (Tropic.Good q8 false false (hnatCast q9.T ^ 4) :)) => have q12 := (@Iff.mp (Tropic.Good q8 false false (hnatCast q9.T ^ 4) :) (Tropic.Good q8 false false (hnatCast q9.T))
       (@Tropic.Step.pow_zero_link q8 _ _ 3 rfl) q6 :); (Tropic.Step.cmp_z _ _ _ _ q11 q12 :)
     let q14 := Scale.v q9.G
     let q15 := Scale.v q9.u
     let q16 := Scale.v (Params.d (cfg z))
     let q17 := Scale.v q9.h
     let q18 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q14 q15) q16) (Scale.v StageSize.R)) q17
     let q19 : (Hy ℝ) := hnatCast (Playhouse.n z.toPlayhouse)
     let q20 := q9.bar
     let q21 := Playhouse.bar z.toPlayhouse ^ 2
     let q22 := Playhouse.master z.toPlayhouse * q19
     let q23 := Tropic.Op.inv q8 q19
     let q24 := NF.ht A / hnatCast q2.n
     let q25 : (Tropic.Basis q8) := { base := 35, env := Tropic.fork q8 14 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => hnatCast q9.T ^ 4) (Tropic.fork q8 1 (fun h => q19) fun h => q10)) (Tropic.fork q8 4
                                        (Tropic.fork q8 3 (fun h => q20) fun h => q21) (Tropic.fork q8 5 (fun h => q22) fun h => hnatCast q9.T))) (Tropic.fork q8 10 (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => Params.overhead (cfg z))
                                        fun h => q16) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 q16) fun h => Tropic.Step.cost q8 (Scale.v StageSize.R))) (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Scale.v StageSize.R) fun h =>
                                        q17) (Tropic.fork q8 13 (fun h => Tropic.Step.cost q8 q17) fun h => q14)))) (Tropic.fork q8 22 (Tropic.fork q8 18 (Tropic.fork q8 16 (Tropic.fork q8 15 (fun h => Tropic.Step.cost q8 q14) fun h =>
       2 * Params.overhead (cfg z)) (Tropic.fork q8 17 (fun h => NF.ht A) fun h => NF.ht A + 2 * Params.overhead (cfg z))) (Tropic.fork q8 20 (Tropic.fork q8 19 (fun h => q4) fun h => 5 * loud z) (Tropic.fork q8 21 (fun h =>
       Tropic.Op.sub q8 q4 (5 * loud z)) fun h => v))) (Tropic.fork q8 26 (Tropic.fork q8 24 (Tropic.fork q8 23 (fun h => q23) fun h => q24) (Tropic.fork q8 25 (fun h => u) fun h => u + q24)) (Tropic.fork q8 28 (Tropic.fork q8 27 (fun h =>
       u + q24 - v) fun h => Tropic.Op.sub q8 (max (u + q24 - v) 0) (u + q24 - v)) (Tropic.fork q8 29 (fun h => max (u + q24 - v) 0) fun h => Tropic.Op.sub q8 q20 (Scale.v StageSize.R))))) }
     have q26 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q25 2 q10 35 rfl rfl)
     have q27 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q26) 5
     have q28 := @Iff.mp _ (¬Tropic.Cmp q8 q15 q20 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
     have q29 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q8 q25 3 q20 35 rfl rfl) _ _ (Tropic.spot_intro q8 q25 4 q21 35 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q28)
     have q30 := Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q29)
     have q33 := fun (q31 : Tropic.Good q8 false false q21) => Tropic.Step.cmp_z _ _ _ _ q28 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q20 q21 1 rfl) q31)
     have q34 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.sharp) q19 (hnatCast q9.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))
     have q35 := Tropic.Step.prod_nz q8 q21 q19 q22 rfl q33 (Tropic.Step.cmp_z _ _ _ _ q34)
     have q36 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q25 4 q21 35 rfl rfl) _ _ (Tropic.spot_intro q8 q25 1 q19 35 rfl rfl) _ _ (Tropic.spot_intro q8 q25 5 q22 35 rfl rfl) rfl q35
     have q37 := Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q36)
     have q38 := Tropic.Mag.ofUnit _ _ q18 _ (@Tropic.Mag.negUnit q8 q25 _ (@Tropic.Mag.ofPow q8 q25 _ _ (@Tropic.spot_intro q8 q25 6 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q25 0 _ 35 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q8 _ _ q10 q11)))
     have q39 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q27 _ q30) _ (Tropic.Mag.plus _ _ _ _ q37 _ q38)
     have q40 := Tropic.spot_intro q8 q25 7 (Params.overhead (cfg z)) 35 rfl rfl
     let q42 := Tropic.Step.two q8
     have q43 := Tropic.spot_intro q8 q25 16 (2 * Params.overhead (cfg z)) 35 rfl rfl
     have q44 := Tropic.Op.scaleMul q8 2 (Params.overhead (cfg z)) (2 * Params.overhead (cfg z)) 1 2 rfl (Tropic.Op.castRow q8 2)
     have q45 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q43 _ _ q40 _ _ q44)
     have q46 := Tropic.Lin.rzPlus _ _ _ q45 _ (@Tropic.Lin.radd q8 q25 _ _ (@Tropic.spot_intro q8 q25 17 _ 35 rfl rfl) _ _ q43 _ _ (@Tropic.spot_intro q8 q25 18 _ 35 rfl rfl) rfl)
     have q47 := Tropic.spot_intro q8 q25 20 (5 * loud z) 35 rfl rfl
     have q48 := Tropic.Op.scaleMul q8 5 q22 (5 * loud z) 1 5 rfl (Tropic.Op.castRow q8 5)
     have q49 := Tropic.Lin.rscale _ _ _ _ q47 _ _ (Tropic.spot_intro q8 q25 5 q22 35 rfl rfl) _ _ q48
     have q50 := Tropic.Lin.rzPlus _ _ _ q49 _ (@Tropic.Lin.rzNeg q8 q25 _ (@Tropic.Lin.radd q8 q25 _ _ (@Tropic.spot_intro q8 q25 21 _ 35 rfl rfl) _ _ q47 q4 _ (@Tropic.spot_intro q8 q25 19 q4 35 rfl rfl) (@Tropic.Op.subRow q8 q4 _)))
     have q51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q25 q22 _ (Tropic.spot_intro q8 q25 5 q22 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q25 18 _ 35 rfl rfl) q4 _ (@Tropic.spot_intro q8 q25 19 q4 35 rfl rfl) rfl) _ q50
     have q52 := Tropic.Lin.ofZero _ _ true q22 _ (Tropic.Lin.rzPlus _ _ _ q46 _ q51)
     have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q25 _ _ (@Tropic.spot_intro q8 q25 27 _ 35 rfl rfl) v _ (@Tropic.spot_intro q8 q25 22 v 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q25 26 _ 35 rfl rfl) (@Tropic.Op.subRow q8 _ v)) _
       (@Tropic.Lin.rzNeg q8 q25 _ (@Tropic.Lin.radd q8 q25 _ _ (@Tropic.spot_intro q8 q25 28 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q25 27 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q25 29 _ 35 rfl rfl) (@Tropic.Op.subRow q8 _ _)))
     have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q25 _ (@Tropic.Lin.radd q8 q25 u _ (@Tropic.spot_intro q8 q25 25 u 35 rfl rfl) q24 _ (Tropic.spot_intro q8 q25 24 q24 35 rfl rfl) _ _
       (@Tropic.spot_intro q8 q25 26 _ 35 rfl rfl) rfl)) _ q55
     have q57 := Tropic.Lin.ofGood _ _ true q24 false _ _ (Tropic.spot_intro q8 q25 25 u 35 rfl rfl) (And.left (Params.Pass.left ok))
     have q58 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q56) (Tropic.Pack.spot (Nat.pow 35 25)) q57
     have q60 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
     have q61 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 300000000) (Q 400000000) q10) (@Iff.refl _) (Q_gap q60)
     have q62 := Tropic.Step.cmp_link q8 q17 (Q 400000000) q10 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q61)
     have q66 := fun (q64 : Tropic.Good q8 false false q23) => Tropic.Step.cmp_z _ _ _ _ q34 (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q19 q23 rfl _ _) q64)
     have q71 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q25 1 q19 35 rfl rfl) _ _ (Tropic.spot_intro q8 q25 23 q23 35 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q34)
     have q73 := Tropic.Mag.ofUnit _ _ q16 _ q71
     have q74 := Tropic.Mag.strong _ _ q16 _ _ _ (Tropic.spot_intro q8 q25 2 q10 35 rfl rfl) _ _ (Tropic.spot_intro q8 q25 3 q20 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))) q62
     have q77 := @Iff.mp _ (¬Tropic.Cmp q8 q16 q20 q10) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))
     have q78 := Tropic.checked q8 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 35 2)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 3)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 35 22)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.spot (Nat.pow 35 23))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 17))
       (Tropic.Pack.spot (Nat.pow 35 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 22)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 35 24))))))))) 35 rfl rfl
     have q83 := Tropic.Lin.ofGood _ _ true q24 false _ _ (@Tropic.spot_intro q8 q25 28 _ 35 rfl rfl) (@Tropic.Op.maxX q8 _ _)
     have q92 := fun (q90 : ¬Tropic.Good q8 true false q23) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast q9.n) 0) (¬Tropic.Good q8 true true q19) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q19) (@And.left _ _ (@Settings.on_n q9)) (@Iff.mp _ _
       (@Tropic.Step.inv_good q8 q19 q23 rfl _ _) (@Tropic.Step.sign_cover q8 q23 q90))
     have q100 := Tropic.Mag.strong _ _ (Scale.v q2.sharp) _ _ _ (Tropic.spot_intro q8 q25 2 q10 35 rfl rfl) _ _ (Tropic.spot_intro q8 q25 3 q20 35 rfl rfl) q77 q62
     have q105 := fun (q53 : Tropic.Promo q8 true q22 (NF.ht A)) => have q63 := (Tropic.Step.cmp_link _ q42 _ _ (Tropic.Step.promo_cmp _ _ _ _ q53) q35 :); have q67 := (Tropic.Step.prod_nz _ (NF.ht A) _ q24 (Tropic.Op.divRow q8
       (NF.ht A) q19) q63 q66 :); have q72 := (Tropic.Mag.ofUnit _ _ q16 _ (@Tropic.Mag.negUnit q8 q25 _ (@Tropic.Mag.ofMul q8 q25 _ _ (Tropic.spot_intro q8 q25 17 (NF.ht A) 35 rfl rfl) q23 _
       (Tropic.spot_intro q8 q25 23 q23 35 rfl rfl) q24 _ (Tropic.spot_intro q8 q25 24 q24 35 rfl rfl) (Tropic.Op.divRow q8 (NF.ht A) q19) q67)) :); have q80 := (fun (q59 : Tropic.Cmp q8 q42 q24 v) =>
       have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q25 22 v 35 rfl rfl) _ _ (Tropic.spot_intro q8 q25 2 q10 35 rfl rfl) (And.right (Params.Pass.right ok)) (Tropic.Step.cmp_link _ _ _ _ q59 q67)
       (Tropic.Mag.rootMark q8 q16) :); have q69 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q25 q16 _ (Tropic.Mag.negUnit _ _ _ q36)) _ q68 :); have q70 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q25 q16 _
       (@Tropic.Mag.ofUnit q8 q25 q16 _ q26) _ (@Tropic.Mag.ofUnit q8 q25 q16 _ (Tropic.Mag.negUnit _ _ _ q29))) _ q69 :); have q75 := (Tropic.Mag.plus _ _ _ _ q74 _ (@Tropic.Mag.plus q8 q25 q16 _ (@Tropic.Mag.weak q8 q25 q16 q42 q22 _
       (Tropic.spot_intro q8 q25 5 q22 35 rfl rfl) _ _ (Tropic.spot_intro q8 q25 17 (NF.ht A) 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q53) q35 (@Tropic.Mag.twoMark q8 q16)) _ (@Tropic.Mag.weak q8 q25 q16 q42 q24 _
       (Tropic.spot_intro q8 q25 24 q24 35 rfl rfl) v _ (Tropic.spot_intro q8 q25 22 v 35 rfl rfl) q59 q67 (@Tropic.Mag.twoMark q8 q16))) :); have q76 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q73 _ q72) _ q75 :);
       have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q25 2 q10 35 rfl rfl) _ _ (Tropic.spot_intro q8 q25 3 q20 35 rfl rfl) q77 q62 _ (Tropic.Mag.plus _ _ _ _ q70 _ q76) q78 :); (Tropic.Mag.finish _ _ q79 :) :);
       have q81 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q25 22 v 35 rfl rfl) q80 :); have q89 := (fun (q87 : ¬Tropic.Good q8 true false (NF.ht A)) => Tropic.Step.promo_sign _ _ _ _ q53
       (Tropic.Step.sign_cover _ _ q87) :); have q93 := (Tropic.Step.prod_sign q8 (NF.ht A) q23 q24 (Tropic.Op.divRow q8 (NF.ht A) q19) false false (Classical.byContradiction q89) (Classical.byContradiction q92) :); have q95 := (fun
       (q86 : Tropic.Good q8 true true q24) => Tropic.Step.prod_nz _ (NF.ht A) _ _ (Tropic.Op.divRow q8 (NF.ht A) q19) q63 q66 (Tropic.Step.sign_zero _ _ q93 q86) :); have q97 := (fun (q54 : ¬Tropic.Promo q8 true q24 (max
       (u + q24 - v) 0)) => have q82 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q8 q25 29 _ 35 rfl rfl) q54 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29))) q82 (Tropic.Pack.spot
       (Nat.pow 35 28)) q83 :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22))) q81 _ q84 :); (Tropic.Lin.finish q8 q25 true q24 true (Tropic.Pack.spot (Nat.pow 35 24))
       (Tropic.spot_intro q8 q25 24 q24 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 25)) (Tropic.Pack.spot (Nat.pow 35 24)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 27)) (Tropic.Pack.spot (Nat.pow 35 22))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 35 26)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 28)) (Tropic.Pack.spot (Nat.pow 35 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29))))))) (Tropic.Pack.spot
       (Nat.pow 35 25))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29))) (Tropic.Pack.spot (Nat.pow 35 28)))))
       (Tropic.Lin.plus _ _ _ _ _ q58 _ q85) 0 (@Tropic.checked q8 q25 _ 35 rfl rfl) q95 :) :); have q98 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q97) :); have q99 := (Tropic.Mag.ofUnit _ _ (Scale.v q2.sharp) _
       (@Tropic.Mag.negUnit q8 q25 _ (@Tropic.Mag.ofMul q8 q25 _ _ (Tropic.spot_intro q8 q25 17 (NF.ht A) 35 rfl rfl) q23 _ (Tropic.spot_intro q8 q25 23 q23 35 rfl rfl) q24 _ (Tropic.spot_intro q8 q25 24 q24 35 rfl rfl) (Tropic.Op.divRow q8
       (NF.ht A) q19) q67)) :); have q101 := (Tropic.Mag.plus _ _ _ _ q99 _ (Tropic.Mag.times _ _ _ _ q100 2) :); have q102 := (Tropic.Mag.plus _ _ _ _ q101 _ (@Tropic.Mag.plus q8 q25 _ _ (@Tropic.Mag.weak q8 q25 _ q42 q22 _
       (Tropic.spot_intro q8 q25 5 q22 35 rfl rfl) _ _ (Tropic.spot_intro q8 q25 17 (NF.ht A) 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q53) q35 (@Tropic.Mag.twoMark q8 _)) _ (@Tropic.Mag.weak q8 q25 _ q42 q24 _
       (Tropic.spot_intro q8 q25 24 q24 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q25 29 _ 35 rfl rfl) q98 q67 (@Tropic.Mag.twoMark q8 _))) :); have q103 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q25 _ _ (@Tropic.Mag.plus q8 q25 _ _
       (@Tropic.Mag.ofUnit q8 q25 _ _ q26) _ (@Tropic.Mag.ofUnit q8 q25 _ _ (Tropic.Mag.negUnit _ _ _ q29))) _ (@Tropic.Mag.plus q8 q25 _ _ (@Tropic.Mag.ofUnit q8 q25 _ _ (Tropic.Mag.negUnit _ _ _ q36)) _
       (@Tropic.Mag.ofUnit q8 q25 _ _ q71))) _ q102 :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 q25 29 _ 35 rfl rfl) _ _ (Tropic.spot_intro q8 q25 2 q10 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h')
       (Tropic.Step.cmp_link _ q42 _ _ q98 q67) _ q103 (@Tropic.checked q8 q25 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q104 :)
     have q106 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q25 17 (NF.ht A) 35 rfl rfl) q105
     have q107 := Tropic.Lin.plus _ _ _ _ _ q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))) q106
     have q115 := Tropic.Step.prod_sign q8 q21 q19 q22 rfl false false (Tropic.Step.pow_even q8 q20 q21 1 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q19 q23 rfl _ _) (Classical.byContradiction q92))
     have q117 := fun (q114 : Tropic.Good q8 true true q22) => Tropic.Step.prod_nz q8 q21 q19 q22 rfl q33 (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Step.sign_zero _ _ q115 q114)
     have q121 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q8 q18 _ _ (@Tropic.Mag.leftMark q8 q18 _ q17 (@Tropic.Mag.rootMark q8 q18)))
     have q124 := Tropic.Mag.strong _ _ q18 _ _ _ (Tropic.spot_intro q8 q25 2 q10 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q25 6 _ 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.bounds q9))) q62
     have q128 := Tropic.spot_intro q8 q25 0 ((hnatCast q9.T ^ 4 : (NSA.Obj.El (fixed ℝ))) :) 35 rfl rfl
     have q129 := @Iff.mp _ (¬Tropic.Cmp q8 q14 q19 (hnatCast q9.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q9))
     have q130 := Tropic.checked q8 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 35 2)) 5) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 3)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 35 6)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))
       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))))))) 35 rfl rfl
     have q132 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q18 _ _ (@Tropic.Mag.leftMark q8 q18 _ q17 (@Tropic.Mag.rootMark q8 q18)))
     have q133 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q25 9 _ 35 rfl rfl) q132
     have q134 := @Iff.mp _ (¬Tropic.Cmp q8 q15 q16 q10) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d _))
     have q135 := Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q8 q25 8 q16 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q25 9 _ 35 rfl rfl) (Tropic.Step.cost_lb q8 q16) (Tropic.Step.cmp_z _ _ _ _ q134) (Tropic.Mag.twoMark q8 q18)
     have q136 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q26) _ (Tropic.Mag.plus _ _ _ _ q133 _ q135)
     have q137 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q25 2 q10 35 rfl rfl) _ _ (Tropic.spot_intro q8 q25 8 q16 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Params.gaps_d _))) q62 _ q136
       (@Tropic.checked q8 q25 _ 35 rfl rfl)
     have q138 := Tropic.spot_intro q8 q25 10 (Tropic.Step.cost q8 (Scale.v StageSize.R)) 35 rfl rfl
     have q139 := Tropic.Mag.marked _ _ _ _ _ q138 (@Tropic.Mag.rightMark q8 q18 _ _ (@Tropic.Mag.leftMark q8 q18 _ q17 (@Tropic.Mag.rootMark q8 q18)))
     have q140 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q26) _ q139
     have q141 := Tropic.spot_intro q8 q25 11 (Scale.v StageSize.R) 35 rfl rfl
     have q143 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q20 _) (@And.left _ _ (@Playhouse.facts _)))
     have q144 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (@Tropic.spot_intro q8 q25 30 _ 35 rfl rfl) q143
     have q147 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
     have q148 := @Iff.mp (0 < q2.bar) (¬Tropic.Good q8 true true q20) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q20) q147
     have q150 := fun (q142 : ¬Tropic.Promo q8 true q20 (Scale.v StageSize.R)) => have q145 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q141 q142) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 35 30))) q144 :); have q146 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q25 _ q20 _ (@Tropic.Lin.radd q8 q25 _ _ (@Tropic.spot_intro q8 q25 30 _ 35 rfl rfl) _ _ q141 q20 _
       (Tropic.spot_intro q8 q25 3 q20 35 rfl rfl) (@Tropic.Op.subRow q8 q20 _))) _ q145 :); (Tropic.Lin.finish q8 q25 true q20 true (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.spot_intro q8 q25 3 q20 35 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 30)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 35 30))))) q146 0 (@Tropic.checked q8 q25 _ 35 rfl rfl) q148 :)
     have q151 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q150)
     have q152 := Tropic.Step.cmp_link _ q42 _ _ q151 (Tropic.Step.cmp_z _ _ _ _ q28)
     have q153 := Tropic.Mag.weak _ _ _ q42 _ _ q141 _ _ q138 (Tropic.Step.cost_lb q8 (Scale.v StageSize.R)) q152 (Tropic.Mag.twoMark q8 q18)
     have q154 := Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q8 q25 3 q20 35 rfl rfl) _ _ q141 q151 (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.twoMark q8 q18)
     have q155 := Tropic.Mag.plus _ _ _ _ q140 _ (Tropic.Mag.plus _ _ _ _ q153 _ q154)
     have q156 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q25 2 q10 35 rfl rfl) _ _ (Tropic.spot_intro q8 q25 3 q20 35 rfl rfl) q77 q62 _ q155 (@Tropic.checked q8 q25 _ 35 rfl rfl)
     have q158 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q25 13 _ 35 rfl rfl) (@Tropic.Mag.rightMark q8 q18 _ q17 (@Tropic.Mag.rootMark q8 q18))
     have q159 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v StageSize.R) q17 q10) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
     have q160 := Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q8 q25 12 q17 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q25 13 _ 35 rfl rfl) (Tropic.Step.cost_lb q8 q17) (Tropic.Step.cmp_z _ _ _ _ q159) (Tropic.Mag.twoMark q8 q18)
     have q161 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q26) _ (Tropic.Mag.plus _ _ _ _ q158 _ q160)
     have q162 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q25 2 q10 35 rfl rfl) _ _ (Tropic.spot_intro q8 q25 12 q17 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q62 _ q161
       (@Tropic.checked q8 q25 _ 35 rfl rfl)
     have q163 := @Iff.mp _ (¬Tropic.Cmp q8 q17 q14 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.on_G q9)))
     have q164 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q25 15 _ 35 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q121)
     have q165 := @Iff.mp _ (¬Tropic.Cmp q8 q42 q14 q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_sharp q9))
     have q166 := Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q8 q25 14 q14 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q25 15 _ 35 rfl rfl) (Tropic.Step.cost_lb q8 q14) (Tropic.Step.cmp_z _ _ _ _ q165) (Tropic.Mag.twoMark q8 q18)
     have q167 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q26) _ (Tropic.Mag.plus _ _ _ _ q164 _ q166)
     have q168 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q25 2 q10 35 rfl rfl) _ _ (Tropic.spot_intro q8 q25 14 q14 35 rfl rfl) q163 q62 _ q167 (@Tropic.checked q8 q25 _ 35 rfl rfl)
     have q170 := fun (q1 : ¬q4 ≤ 5 * loud z) => have q111 := (fun (q109 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q4 (5 * loud z))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q4 _) (@Tropic.Step.sign_cover q8 _ q109)) :);
       have q112 := (Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q8 q25 21 _ 35 rfl rfl) (Classical.byContradiction q111) :); have q119 := (fun (q41 : ¬Tropic.Cmp q8 q42 q22 (Params.overhead (cfg z))) =>
       have q108 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q40 q41) 2 :); have q113 := (Tropic.Lin.plus _ _ _ _ _ q108 (Tropic.Pack.spot
       (Nat.pow 35 21)) q112 :); (Tropic.Lin.finish q8 q25 true q22 true (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.spot_intro q8 q25 5 q22 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 7)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 17))
       (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 35 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 5)) 5))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 21)) (Tropic.Pack.spot (Nat.pow 35 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))))
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) 2) (Tropic.Pack.spot (Nat.pow 35 21)))) (Tropic.Lin.plus _ _ _ _ _ q107 _ q113) 3 (@Tropic.checked q8 q25 _ 35 rfl rfl) q117 :) :);
       have q120 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q119) q35 :); have q122 := (Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ (Tropic.spot_intro q8 q25 2 q10 35 rfl rfl) (@And.right _ _ (@Params.overhead_mod _)) q120
       (Tropic.Mag.rightMark _ _ _ _ q121) :); have q123 := (Tropic.Mag.plus _ _ _ _ q122 _ (@Tropic.Mag.times q8 q25 q18 _ (@Tropic.Mag.strong q8 q25 q18 q16 q10 _ (Tropic.spot_intro q8 q25 2 q10 35 rfl rfl) q20 _
       (Tropic.spot_intro q8 q25 3 q20 35 rfl rfl) q77 q62) 2) :); have q125 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q25 5 q22 35 rfl rfl) _ _ q40 (Classical.byContradiction q119) q35 (Tropic.Mag.twoMark q8 q18) :);
       have q126 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q124 4) _ q125 :); have q127 := (Tropic.Mag.plus _ _ _ _ q39 _ (Tropic.Mag.plus _ _ _ _ q123 _ q126) :); have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _ q128 _ _
       (Tropic.spot_intro q8 q25 1 q19 35 rfl rfl) q129 q13 _ q127 q130 :); have q157 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q131 q137) q156 :); have q169 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q157 q162) q168 :); (Tropic.Mag.finish _ _ q169 :)
     exact Classical.byContradiction q170)
  have t := z.loud_fits (lo.trans (by (set_option backward.isDefEq.respectTransparency false in
                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
                                       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                       let q6 : (Hy ℝ) := hnatCast (Playhouse.n z.toPlayhouse)
                                       let q7 := Playhouse.master z.toPlayhouse * q6
                                       have q8 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 5 * loud z) fun h => q7) (Tropic.fork q5 2 (fun h => 6 * loud z) fun h => Tropic.Op.sub q5
                                         (5 * loud z) (6 * loud z)) }) 0 (5 * loud z) 19 rfl rfl
                                       have q9 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 5 * loud z) fun h => q7) (Tropic.fork q5 2 (fun h => 6 * loud z) fun h => Tropic.Op.sub q5
                                         (5 * loud z) (6 * loud z)) }) 1 q7 19 rfl rfl
                                       have q10 := Tropic.Op.scaleMul q5 5 q7 (5 * loud z) 1 5 rfl (Tropic.Op.castRow q5 5)
                                       have q11 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q8 _ _ q9 _ _ q10)
                                       have q12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 19 rfl rfl) q7 _ q9 1 6 (@Tropic.Op.scaleMul q5 _ q7 _ 1 6 rfl (@Tropic.Op.castRow q5 6))) _
                                         (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 19 rfl rfl) _ _ q8 (@Tropic.Op.subRow q5 _ _)))
                                       have q13 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12)
                                       have q17 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 5 * loud z) fun h => q7) (Tropic.fork q5 2 (fun h => 6 * loud z) fun h => Tropic.Op.sub q5
                                         (5 * loud z) (6 * loud z)) }) 3 (Tropic.Op.sub q5 (5 * loud z) (6 * loud z)) 19 rfl rfl
                                       let q22 := Playhouse.bar z.toPlayhouse ^ 2
                                       have q24 := fun (q21 : Tropic.Good q5 false false q22) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))) (@Iff.mp _ _
                                         (@Tropic.Step.pow_zero_link q5 _ q22 1 rfl) q21)
                                       have q25 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (Playhouse.high z.toPlayhouse).G) q6 (hnatCast (Playhouse.high z.toPlayhouse).T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
                                       have q28 := fun (q26 : ¬Tropic.Good q5 true false q6) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast (Playhouse.high z.toPlayhouse).n) 0) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5
                                         (Tropic.Step.zero q5) q6) (@And.left _ _ (@Settings.on_n _)) (Tropic.Step.sign_cover _ _ q26)
                                       have q29 := Tropic.Step.prod_sign q5 q22 q6 q7 rfl false false (@Tropic.Step.pow_even q5 _ q22 1 rfl) (Classical.byContradiction q28)
                                       have q31 := fun (q20 : Tropic.Good q5 true true q7) => Tropic.Step.prod_nz q5 q22 q6 q7 rfl q24 (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Step.sign_zero _ _ q29 q20)
                                       have q33 := fun (q1 : ¬5 * loud z ≤ 6 * loud z) => have q16 := (fun (q14 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 (5 * loud z) (6 * loud z))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ _)
                                         (@Tropic.Step.sign_cover q5 _ q14)) :); have q18 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q17 (Classical.byContradiction q16) :); have q19 := (Tropic.Lin.plus _ _ _ _ _ q13 (Tropic.Pack.spot
                                         (Nat.pow 19 3)) q18 :); (Tropic.Lin.finish q5 ({ base := 19, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 5 * loud z) fun h => q7) (Tropic.fork q5 2 (fun h => 6 * loud z) fun h =>
                                                                    Tropic.Op.sub q5 (5 * loud z) (6 * loud z)) }) true q7 true (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 5))))
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 6)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 19 0))))))) (Tropic.Pack.spot (Nat.pow 19 3))) q19 0 (@Tropic.checked q5 _ _ 19 rfl rfl) q31 :)
                                       exact Classical.byContradiction q33)))
  rw [←z.motor.strut_table ok.ok,z.panel_strut]
  refine And.imp (b.tight_mono lo) id ?_
  have p := ok.ok
  (suffices q0 : ∀ (P : Production) (S : Shape (Production.frame P).g) (F : Production.Panel P S) (capture : Shape (Production.frame P).g) (x : Bundle
     (Production.frame P).C capture) {A : Matrix P.L P.L P.K}, Integral A → ∀ {f : Shape.Hom capture S}, Production.Panel.Tight F x (P.bar ^ 2 * Nat.cast P.dial.n) f → 2 * Real.exp
     (P.bar ^ 2 * Nat.cast P.dial.n + (rowHt A + Nat.cast 2 * Kit.surcharge P.kit)) < 2 ^ P.dial.k → ∀ (capture_1 : Finite P.L), Production.Panel.Tight F x (P.bar ^ 2 * Nat.cast P.dial.n + (rowHt A + Nat.cast 2 * Kit.surcharge P.kit))
     (Production.Panel.strut F (Kit.table P.kit A) ∘ₗ f) ∧ Production.Panel.dye x F (Production.Panel.strut F (Kit.table P.kit A) ∘ₗ f) = Production.Panel.belt F (fun x => A) (Production.Panel.dye x F f) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Production
      let q5 := z.toPlayhouse
      let q6 := q5.p
      let q10 := fixed Frame
      let q11 := Playhouse.input q5 z.v
      let q17 := Input.shapes q11
      let q26 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6
      let q27 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
        (Production.frame ρ.2).g) q17 q26 (Playhouse.wire q5 z.v z.r).val)
      have q28 := thePanel._proof_3 q5 z.v
      have q29 := piPresent q5 z.v
      have q30 := thePanel._proof_6 q5 z.v
      let q31 := thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2)
        (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q17 q26 (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun
        (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) q26 (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2)
        (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q17 q26 (@Subtype.val (NSA.Obj.El q17) (fun
        (a : NSA.Obj.El q17) => Input.Active q11 a) (Playhouse.wire q5 z.v Rack.solo)))) q28) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma
        (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery)
        (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery)
        (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery)
        (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery)
        (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) =>
        Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g)
        (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2))
        (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) q6)
        (@Subtype.val (NSA.Obj.El q17) (fun (a : NSA.Obj.El q17) => Input.Active q11 a) (Playhouse.wire q5 z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) q17
        (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) q26 (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))))
        (@Subtype.val (NSA.Obj.El q17) (fun (a : NSA.Obj.El q17) => Input.Active q11 a) (Playhouse.wire q5 z.v Rack.big))) q29) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) q17 q26 (@Subtype.val (NSA.Obj.El q17) (fun (a : NSA.Obj.El q17) => Input.Active q11 a) (Playhouse.wire q5 z.v Rack.big)))) q30
      let q40 := Input.shapes (feed z)
      let q54 := fixed Scenery
      let q55 := sceneOf q6
      let q58 := GermKit.U.standard Type
      let q59 := (cfg z).L
      let q63 := fixed StationField
      let q64 := (cfg z).k
      let q75 := NF.mat q64 q59 q59
      let q91 := Input.Map (feed z) b.R (String z)
      let q100 := Playhouse.master q5
      let q101 : (Hy ℝ) := hnatCast (Playhouse.n q5)
      let q102 := Playhouse.bar q5
      have q103 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 q102
      let q108 := fixed ℝ
      have q111 := @hnatCast._proof_1 ℝ Real.instNatCast (Playhouse.n q5)
      have q121 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q122 := Params.overhead (cfg z)
      let q123 := 2 * q122
      let q124 := NF.ht A + q123
      have q135 := @instAddHy._proof_1 ℝ Real.instAdd (NF.ht A) q123
      let q153 := loud z + q124
      let q159 := (Playhouse.chassis q5 z.v z.r).toParams
      let q162 := q159.L
      let q198 : (Input.Reg q11) := (base z).motor.w
      let q199 := Params.table q159 A
      let q200 := Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) (fun ρ => Matrix (ρ.1.1.2.L × Arch ρ.1.1.2.K) (ρ.1.1.2.L × Arch ρ.1.1.2.K) ℤ) (Params.intGrid
        (cfg z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) q27 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
        (Production.frame ρ.2).g) q17 q26 (String z).val) q31) q199
      let q201 := Input.Map (feed z) (String z) (String z)
      have q242 := fun (q202 : ShelfModel.Stage) => have q240 := (fun (q203 : ShelfModel.Sample → Production) (q204 : Rep q202 q6 q203) => have q205 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _
        (@Transfer.Prog.models_push q202 (PUnit.{1}) _ q4 _ _ _ q203 (@Transfer.Prog.models_empty q202) q204) :); have q206 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ q11.f _ (fun i => Production.frame (q203 i))
        (@Transfer.Prog.models_empty q202) q205 :); have q207 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q206 :); have q239 := (fun (q208 : Reidx q202) (q209 : (i : ShelfModel.Sample) → Shape (Production.frame (q203
        (q208.run i))).g) (q210 : Rep q208.stage (String z).val q209) => have q211 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q203 (q208.run i)) (@Transfer.Prog.models_empty q208.stage)
        (Rep.reidx q204 q208) :); have q212 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q17 _ ((Playhouse.wire q5 z.v z.r).val) _ q209 q211 q210 :); have q213 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Production.Panel ρ.1.2 ρ.2) _ _ q212 :); have q238 := (fun (q214 : Reidx q208.stage) (q215 : (i : ShelfModel.Sample) → Production.Panel (q203 (q208.run (q214.run i))) (q209 (q214.run i))) (q216 : Rep q214.stage q31 q215) =>
        have q217 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q54 _ q55 _ (fun i => (q203 (q208.run (q214.run i))).toScenery) (@Transfer.Prog.models_empty q214.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q54 (sceneOf._proof_1 q6) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q214.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q204 q208) q214))) :); have q218 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q217 :);
        have q219 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ ((cfg z).L) _ (fun i => (q203 (q208.run (q214.run i))).L) (@Transfer.Prog.models_empty q214.stage) q218 :); have q220 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q63 _ ((cfg z).k) _ (fun i => (q203 (q208.run (q214.run i))).toStationField) q219 (@Transfer.Prog.rep_read _ _ _ _ _ q63 (snapshot._proof_1 q55) _ q217) :); have q221 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix
        (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) _ _ q220 :); have q236 := (fun (q222 : Reidx q214.stage) (q223 : (i : ShelfModel.Sample) → Matrix ((q203 (q208.run (q214.run (q222.run i)))).L × Arch (q203 (q208.run (q214.run
        (q222.run i)))).K) ((q203 (q208.run (q214.run (q222.run i)))).L × Arch (q203 (q208.run (q214.run (q222.run i)))).K) ℤ) (q224 : Rep q222.stage q199 q223) => have q225 := (Rep.reidx (Rep.reidx (Rep.reidx q204 q208) q214) q222 :);
        have q226 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q203 (q208.run (q214.run (q222.run i)))) (@Transfer.Prog.models_empty q222.stage) q225 :); have q227 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape (Production.frame ρ.2).g) q17 _ ((String z).val) _ (fun i => q209 (q214.run (q222.run i))) q226 (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ q209 q210 q214) q222) :); have q228 := (Transfer.Prog.models_push _ (fun ρ =>
        Production.Panel ρ.1.2 ρ.2) q27 _ q31 _ (fun i => q215 (q222.run i)) q227 (@Rep.reidx _ q27 _ q31 q215 q216 q222) :); have q229 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.1.2.L × Arch ρ.1.1.2.K)
        (ρ.1.1.2.L × Arch ρ.1.1.2.K) ℤ) (Params.intGrid (cfg z)) _ q199 _ q223 q228 q224 :); have q230 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q203 (q208.run (q214.run
        (q222.run i))))) (@Transfer.Prog.models_empty q222.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q10 (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q222.stage) q225)) :); have q231 := (Rep.reidx (@Rep.reidx _ q17 _ _ q209 q210 q214) q222 :); have q232 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q40 _ ((String z).val) _ (fun i => q209
        (q214.run (q222.run i))) q230 q231 :); have q233 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q40 _ ((String z).val) _ (fun i => q209 (q214.run (q222.run i))) q232 q231 :); have q234 := (Transfer.Prog.rep_readType _
        (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q233 :); have q235 := (@Transfer.Prog.fits q222.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) × Matrix
        (ρ.1.1.2.L × Arch ρ.1.1.2.K) (ρ.1.1.2.L × Arch ρ.1.1.2.K) ℤ) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.1.2) (fun ρ => Production.Panel.strut ρ.1.2 ρ.2) q200 q201 (fun i => ⟨⟨⟨⟨PUnit.unit, q203 (q208.run (q214.run (q222.run i)))⟩, q209
        (q214.run (q222.run i))⟩, q215 (q222.run i)⟩, q223 i⟩) q229 q234 :); (Transfer.doneBase q222.stage _ q235 :) :); (Transfer.discharge _ _ (Params.intGrid (cfg z)) _ _ q221 q236 :) :); (Transfer.discharge _ _ _ _ _ q213 q238 :) :);
        (Transfer.discharge _ _ q17 _ _ q207 q239 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q202 (Type 2) Production) q240 :)
      have q243 := Transfer.doneClose _ _ q242
      let q244 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) × Matrix (ρ.1.1.2.L × Arch ρ.1.1.2.K) (ρ.1.1.2.L × Arch ρ.1.1.2.K) ℤ) (fun ρ =>
        Shape.Hom ρ.1.1.2 ρ.1.1.2) (fun ρ => Production.Panel.strut ρ.1.2 ρ.2) q200 q201 q243
      let q258 := Knobs.Arr.comp q244 f
      have q265 := @Swab._proof_2 z
      have q266 := @Swab._proof_5 z
      have q267 := @Swab._proof_6 z
      have q271 := @belt._proof_3 z b (Params.vert (cfg z) A) (dye b f)
      have q309 := fun (q1 : ShelfModel.Stage) => have q307 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q6 q2) => have q305 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), q2 (q7.run i) = q2 (q7.run i)) =>
        have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q7)) :);
        have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ q11.f _ (fun i => Production.frame (q2 (q7.run i))) (@Transfer.Prog.models_empty q7.stage) q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Shape ρ.2.g) _ _ q12 :); have q304 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q7.run (q14.run i)))).g) (q16 : Rep q14.stage (String z).val q15) => have q302 := (fun
        (q18 : Reidx q14.stage) (q19 : ∀ (i : ShelfModel.Sample), q15 (q18.run i) = q15 (q18.run i)) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q14.run (q18.run i))))
        (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q18) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q17 _ ((Playhouse.wire q5 z.v z.r).val) _ (fun i => q15
        (q18.run i)) q20 (@Rep.reidx _ q17 _ _ q15 q16 q18) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Panel ρ.1.2 ρ.2) _ _ q21 :); have q301 := (fun (q23 : Reidx q18.stage)
        (q24 : (i : ShelfModel.Sample) → Production.Panel (q2 (q7.run (q14.run (q18.run (q23.run i))))) (q15 (q18.run (q23.run i)))) (q25 : Rep q23.stage q31 q24) => have q299 := (fun (q32 : Reidx q23.stage)
        (q33 : ∀ (i : ShelfModel.Sample), q24 (q32.run i) = q24 (q32.run i)) => have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q18) q23) q32)) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _
        (fun i => Production.frame (q2 (q7.run (q14.run (q18.run (q23.run (q32.run i))))))) (@Transfer.Prog.models_empty q32.stage) q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q35 :); have q298 := (fun
        (q37 : Reidx q32.stage) (q38 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run i)))))))).g) (q39 : Rep q37.stage b.R.val q38) => have q41 := (Transfer.Prog.models_push _
        (fun ρ => Production) q4 _ ((Playhouse.showing q5 z.v).p) _ (fun i => q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run i))))))) (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q18) q23) q32) q37) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ q41 :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run i)))))))) (@Transfer.Prog.models_empty q37.stage) q42 :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q40 _ b.R.val _ q38 q43 q39 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q44 :); have q84 := (Rep.reidx (@Rep.reidx _ q17 _ _ _
        (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ q15 q16 q18) q23) q32) q37 :); have q297 := (fun (q46 : Reidx q37.stage) (q47 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q7.run (q14.run (q18.run (q23.run (q32.run
        (q37.run (q46.run i))))))))).C (q38 (q46.run i))) (q48 : Rep q46.stage b.x q47) => have q51 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q14) q18) q23) q32) q37) q46 :); have q295 := (fun (q49 : Reidx q46.stage) (q50 : ∀ (i : ShelfModel.Sample), q47 (q49.run i) = q47 (q49.run i)) => have q52 := (Transfer.Prog.models_push _ (fun ρ =>
        Production) q4 _ q6 _ (fun i => q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run i))))))))) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx q51 q49) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _
        (sceneOf._proof_1 q6) _ q52 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q54 _ q55 _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run i))))))))).toScenery)
        (@Transfer.Prog.models_empty q49.stage) q53 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q56 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ q59 _ (fun i => (q2 (q7.run (q14.run (q18.run
        (q23.run (q32.run (q37.run (q46.run (q49.run i))))))))).L) (@Transfer.Prog.models_empty q49.stage) q57 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ q59 _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run
        (q32.run (q37.run (q46.run (q49.run i))))))))).L) q60 q57 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q55) _ q56 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => StationField) q63 _ q64 _ (fun i => (q2
        (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run i))))))))).toStationField) q61 q62 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q65 :); have q94 := (Rep.reidx
        (@Rep.reidx _ q27 _ q31 _ (@Rep.reidx _ q27 _ q31 _ (@Rep.reidx _ q27 _ q31 q24 q25 q32) q37) q46) q49 :); have q293 := (fun (q67 : Reidx q49.stage) (q68 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run (q14.run (q18.run (q23.run
        (q32.run (q37.run (q46.run (q49.run (q67.run i)))))))))).L (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run i)))))))))).L (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run
        (q67.run i)))))))))).K) (q69 : Rep q67.stage A q68) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q54 _ q55 _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run
        (q67.run i)))))))))).toScenery) (@Transfer.Prog.models_empty q67.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q54 (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q67.stage)
        (@Rep.reidx _ q4 _ _ _ (Rep.reidx q51 q49) q67))) :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q55) _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => StationField) q63 _ q64 _ (fun i => (q2 (q7.run
        (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run i)))))))))).toStationField) (@Transfer.Prog.models_empty q67.stage) q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ q59 _ (fun i => (q2
        (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run i)))))))))).L) q72 (@Transfer.Prog.rep_readType _ _ _ _ _ q70) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ q59 _ (fun i => (q2
        (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run i)))))))))).L) q73 (@Transfer.Prog.rep_readType _ _ _ _ _ q70) :); have q76 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q75 _ A _ q68 q74 q69 :); have q77 := (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q76 :); have q85 := (Rep.reidx (Rep.reidx (Rep.reidx q84 q46) q49) q67 :); have q292 := (fun
        (q78 : Reidx q67.stage) (q79 : ∀ (i : ShelfModel.Sample), Integral (q68 (q78.run i))) => have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q78.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q51 q49) q67) q78)) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _
        (fun i => Production.frame (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run i)))))))))))) (@Transfer.Prog.models_empty q78.stage) q80 :); have q82 := (Rep.reidx (@Rep.reidx _ q40 _ _ _
        (@Rep.reidx _ q40 _ _ _ (@Rep.reidx _ q40 _ _ q38 q39 q46) q49) q67) q78 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q40 _ b.R.val _ (fun i => q38 (q46.run (q49.run (q67.run (q78.run i))))) q81 q82 :);
        have q86 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q40 _ ((String z).val) _ (fun i => q15 (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run i))))))))) q83 (Rep.reidx q85 q78) :);
        have q87 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q86 :); have q291 := (fun (q88 : Reidx q78.stage) (q89 : (i : ShelfModel.Sample) → Shape.Hom (q38 (q46.run (q49.run (q67.run (q78.run (q88.run i)))))) (q15
        (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run i))))))))))) (q90 : Rep q88.stage f q89) => have q92 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q14.run
        (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run i)))))))))))) (@Transfer.Prog.models_empty q88.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (Rep.reidx q51 q49) q67) q78) q88) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q17 _ ((String z).val) _ (fun i => q15 (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run
        (q88.run i)))))))))) q92 (@Rep.reidx _ q17 _ _ _ (Rep.reidx q85 q78) q88) :); have q95 := (Rep.reidx (Rep.reidx (Rep.reidx q94 q67) q78) q88 :); have q96 := (Transfer.Prog.models_push _ (fun ρ =>
        Production.Panel ρ.1.2 ρ.2) q27 _ q31 _ (fun i => q24 (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run i)))))))) q93 q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Shape
        (Production.frame ρ.1.1.2).g) q40 _ b.R.val _ (fun i => q38 (q46.run (q49.run (q67.run (q78.run (q88.run i)))))) q96 (@Rep.reidx _ q40 _ _ _ q82 q88) :); have q98 := (Rep.reidx (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _
        (@Rep.reidx _ _ _ b.x q47 q48 q49) q67) q78) q88 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q47 (q49.run (q67.run (q78.run
        (q88.run i))))) q97 q98 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run i))))))))))))
        (@Transfer.Prog.models_empty q88.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q51 q49) q67) q78) q88) :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q104 :);
        have q106 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q54 _ q55 _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run i)))))))))))).toScenery)
        (@Transfer.Prog.models_empty q88.stage) q105 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q55) _ q106 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q108 _ q102 _ (fun i => (q2 (q7.run (q14.run
        (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run i)))))))))))).bar) (@Transfer.Prog.models_empty q88.stage) q107 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q108 _ q100 _ (fun i => (q2
        (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run i)))))))))))).bar ^ 2 :) (@Transfer.Prog.models_empty q88.stage) (Transfer.Prog.rep_read _ _ _ _ _ q103 _ q109) :);
        have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q55) _ q106 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Playhouse.n q5) _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q32.run
        (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run i)))))))))))).dial.n) (@Transfer.Prog.models_empty q88.stage) q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q108 _ q101 _ (fun i => Nat.cast (q2 (q7.run
        (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run i)))))))))))).dial.n) q110 (Transfer.Prog.rep_read _ _ _ _ _ q111 _ q113) :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q100 q101) _ q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q108 _ (loud z) _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run
        (q78.run (q88.run i)))))))))))).bar ^ 2 * Nat.cast (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run i)))))))))))).dial.n :) q99 q115 :); have q117 := (Transfer.Prog.models_push _
        (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.1.1.1.2) q91 _ f _ q89 q116 q90 :); have q118 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Panel.Tight ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q117 :); have q290 := (fun (q119 : Reidx q88.stage)
        (q120 : (∀ (i : ShelfModel.Sample), Production.Panel.Tight (q24 (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run i))))))))) (q47 (q49.run (q67.run (q78.run (q88.run (q119.run i)))))) ((q2 (q7.run (q14.run
        (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run i))))))))))))).bar ^ 2 * Nat.cast (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run
        (q119.run i))))))))))))).dial.n) (q89 (q119.run i)) :)) => have q125 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q51 q49) q67) q78) q88) q119 :);
        have q126 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run i)))))))))))))
        (@Transfer.Prog.models_empty q119.stage) q125 :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q54 _ q55 _ (fun i => (q2 (q7.run
        (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run i))))))))))))).toScenery) (@Transfer.Prog.models_empty q119.stage) q127 :); have q129 := (Transfer.Prog.rep_read _ _ _ _ _
        (snapshot._proof_6 q55) _ q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q108 _ q102 _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run
        (q119.run i))))))))))))).bar) (@Transfer.Prog.models_empty q119.stage) q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q108 _ q100 _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run
        (q49.run (q67.run (q78.run (q88.run (q119.run i))))))))))))).bar ^ 2 :) (@Transfer.Prog.models_empty q119.stage) (Transfer.Prog.rep_read _ _ _ _ _ q103 _ q130) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q108 _ q101 _
        (fun i => Nat.cast (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run i))))))))))))).dial.n) q131 (@Transfer.Prog.rep_read _ _ _ _ _ q108 q111 _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q119.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_5 q55) _ q128))) :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q100 q101) _ q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q108 _ (loud z) _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run
        (q78.run (q88.run (q119.run i))))))))))))).bar ^ 2 * Nat.cast (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run i))))))))))))).dial.n :)
        (@Transfer.Prog.models_empty q119.stage) q133 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => StationField) q63 _ q64 _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run
        (q88.run (q119.run i))))))))))))).toStationField) (@Transfer.Prog.models_empty q119.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q63 (snapshot._proof_1 q55) _ q128) :); have q137 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.2.L) _ _ q128 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ q59 _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run
        (q119.run i))))))))))))).L) q136 q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ q59 _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run
        (q119.run i))))))))))))).L) q138 q137 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q75 _ A _ (fun i => q68 (q78.run (q88.run (q119.run i)))) q139 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A _
        (@Rep.reidx _ _ _ A q68 q69 q78) q88) q119) :); have q141 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.ht._proof_1 q64 q59 q59 A) _ q140 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q108 _ (NF.ht A) _ (fun i => rowHt (q68
        (q78.run (q88.run (q119.run i))))) (@Transfer.Prog.models_empty q119.stage) q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q108 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q119.stage)
        (@Transfer.tr_std q119.stage ℝ (Nat.cast 2)) :); have q144 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_3 q55) _ q128 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => StationField) q63 _ ((cfg z).k) _ (fun i => (q2
        (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run i))))))))))))).toStationField) (@Transfer.Prog.models_empty q119.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q63
        (snapshot._proof_1 q55) _ q128) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.2.K) (NF.kits q64) _ ((cfg z).kit) _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run
        (q78.run (q88.run (q119.run i))))))))))))).kit) q145 q144 :); have q147 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.overhead._proof_3 (cfg z)) _ q146 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q108 _ q122 _
        (fun i => Kit.surcharge (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run i))))))))))))).kit) q143 q147 :); have q149 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul 2 q122) _ q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q108 _ q123 _ (fun i => Nat.cast 2 * Kit.surcharge (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run
        (q49.run (q67.run (q78.run (q88.run (q119.run i))))))))))))).kit) q142 q149 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q108 _ q124 _ (fun i => rowHt (q68 (q78.run (q88.run (q119.run i)))) + Nat.cast 2 * Kit.surcharge
        (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run i))))))))))))).kit) q134 (Transfer.Prog.rep_read _ _ _ _ _ q135 _ q150) :);
        have q152 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (loud z) q124) _ q151 :); have q154 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q108 _ q153 _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run
        (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run i))))))))))))).bar ^ 2 * Nat.cast (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run
        (q119.run i))))))))))))).dial.n + (rowHt (q68 (q78.run (q88.run (q119.run i)))) + Nat.cast 2 * Kit.surcharge (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run
        (q119.run i))))))))))))).kit) :) (@Transfer.Prog.models_empty q119.stage) q152 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run
        (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run i))))))))))))) q154 q125 :); have q156 := (Transfer.Prog.tr_readProp _ ((fun ρ =>
        2 * Real.exp ρ.1.2 < 2 ^ ρ.2.dial.k : ((_ : (_ : PUnit.{1}) × ℝ) × Production → Prop)) :) _ _ q155 :); have q289 := (fun (q157 : Reidx q119.stage) (q158 : (∀ (i : ShelfModel.Sample), 2 * Real.exp ((q2 (q7.run (q14.run (q18.run
        (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run i)))))))))))))).bar ^ 2 * Nat.cast (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run
        (q119.run (q157.run i)))))))))))))).dial.n + (rowHt (q68 (q78.run (q88.run (q119.run (q157.run i))))) + Nat.cast 2 * Kit.surcharge (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run
        (q119.run (q157.run i)))))))))))))).kit)) < 2 ^ (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run i)))))))))))))).dial.k :)) =>
        have q160 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q54 _ q55 _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run i)))))))))))))).toScenery)
        (@Transfer.Prog.models_empty q157.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q54 (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q157.stage)
        (@Rep.reidx _ q4 _ _ _ q125 q157))) :); have q161 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q160 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ q162 _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run
        (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run i)))))))))))))).L) (@Transfer.Prog.models_empty q157.stage) q161 :); have q164 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q163 :);
        have q186 := (Rep.reidx (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q68 q69 q78) q88) q119) q157 :); have q287 := (fun (q165 : Reidx q157.stage) (q166 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run (q14.run
        (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))).L) => have q167 := (Rep.reidx (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ _
        (Rep.reidx q85 q78) q88) q119) q157) q165 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run
        (q119.run (q157.run (q165.run i))))))))))))))) (@Transfer.Prog.models_empty q165.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q125 q157) q165) :); have q169 := (Transfer.Prog.models_push _ (fun ρ => Shape
        (Production.frame ρ.2).g) q17 _ ((String z).val) _ (fun i => q15 (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))) q168 q167 :);
        have q170 := (Transfer.Prog.models_push _ (fun ρ => Production.Panel ρ.1.2 ρ.2) q27 _ q31 _ (fun i => q24 (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))) q169
        (@Rep.reidx _ q27 _ q31 _ (@Rep.reidx _ q27 _ q31 _ (@Rep.reidx _ q27 _ q31 _ q95 q119) q157) q165) :); have q171 := (Rep.reidx (@Rep.reidx _ q40 _ _ _ (@Rep.reidx _ q40 _ _ _ (@Rep.reidx _ q40 _ _ _ q82 q88) q119) q157) q165 :);
        have q172 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.2).g) q40 _ b.R.val _ (fun i => q38 (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))) q170 q171 :);
        have q173 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q47 (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i)))))))) q172
        (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _ q98 q119) q157) q165) :); have q174 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _
        (@Transfer.Prog.models_empty q165.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q125 q157) q165)) :); have q175 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q54 _ q55 _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run
        (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))).toScenery) (@Transfer.Prog.models_empty q165.stage) q174 :); have q176 := (Transfer.Prog.rep_read _ _ _ _ _
        (snapshot._proof_6 q55) _ q175 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q108 _ q102 _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run
        (q157.run (q165.run i))))))))))))))).bar) (@Transfer.Prog.models_empty q165.stage) q176 :); have q178 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q108 _ q100 _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run
        (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))).bar ^ 2 :) (@Transfer.Prog.models_empty q165.stage) (Transfer.Prog.rep_read _ _ _ _ _ q103 _ q177) :);
        have q179 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q108 _ q101 _ (fun i => Nat.cast (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run
        (q165.run i))))))))))))))).dial.n) q178 (@Transfer.Prog.rep_read _ _ _ _ _ q108 q111 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q165.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
        (snapshot._proof_5 q55) _ q175))) :); have q180 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q100 q101) _ q179 :); have q181 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q108 _ (loud z) _ (fun i => (q2
        (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))).bar ^ 2 * Nat.cast (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run
        (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))).dial.n :) (@Transfer.Prog.models_empty q165.stage) q180 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => StationField) q63 _ q64 _ (fun i =>
        (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))).toStationField) (@Transfer.Prog.models_empty q165.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q63 (snapshot._proof_1 q55) _ q175) :); have q183 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q175 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ q59 _ (fun i => (q2
        (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))).L) q182 q183 :); have q185 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ q59 _
        (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))).L) q184 q183 :); have q187 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) q75 _ A _ (fun i => q68 (q78.run (q88.run (q119.run (q157.run (q165.run i)))))) q185 (Rep.reidx q186 q165) :); have q188 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.ht._proof_1 q64 q59 q59 A) _ q187 :);
        have q189 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q108 _ (NF.ht A) _ (fun i => rowHt (q68 (q78.run (q88.run (q119.run (q157.run (q165.run i))))))) (@Transfer.Prog.models_empty q165.stage) q188 :);
        have q190 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q108 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q165.stage) (@Transfer.tr_std q165.stage ℝ (Nat.cast 2)) :); have q191 := (Transfer.Prog.rep_read _ _ _ _ _
        (Params.overhead._proof_3 (cfg z)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q63 _ _ _ _ (@Transfer.Prog.models_empty q165.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q63
        (snapshot._proof_1 q55) _ q175)) (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_3 q55) _ q175)) :); have q192 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q108 _ q122 _ (fun i => Kit.surcharge (q2 (q7.run (q14.run (q18.run
        (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))).kit) q190 q191 :); have q193 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul 2 q122) _ q192 :); have q194 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q108 _ q123 _ (fun i => Nat.cast 2 * Kit.surcharge (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run
        (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))).kit) q189 q193 :); have q195 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q108 _ q124 _ (fun i => rowHt (q68 (q78.run (q88.run (q119.run (q157.run
        (q165.run i)))))) + Nat.cast 2 * Kit.surcharge (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))).kit) q181
        (Transfer.Prog.rep_read _ _ _ _ _ q135 _ q194) :); have q196 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (loud z) q124) _ q195 :); have q197 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q108 _ q153 _
        (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))).bar ^ 2 * Nat.cast (q2 (q7.run (q14.run (q18.run (q23.run (q32.run
        (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))).dial.n + (rowHt (q68 (q78.run (q88.run (q119.run (q157.run (q165.run i)))))) + Nat.cast 2 * Kit.surcharge (q2 (q7.run (q14.run
        (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))).kit) :) q173 q196 :); have q245 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1
        ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q165.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q125 q157) q165)) :);
        have q246 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ q11.f _ (fun i => Production.frame (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run
        (q165.run i)))))))))))))))) (@Transfer.Prog.models_empty q165.stage) q245 :); have q247 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q17 _ b.R.val _ (fun i => q38 (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run
        (q157.run (q165.run i))))))))) q246 q171 :); have q248 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q17 _ q198.val _ (fun i => q15 (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run
        (q119.run (q157.run (q165.run i))))))))))))) q247 q167 :); have q249 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q17 _ q198.val _ (fun i => q15 (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run
        (q88.run (q119.run (q157.run (q165.run i))))))))))))) q248 q167 :); have q250 := (@Transfer.Prog.models_assumeProof q165.stage ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push
        ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q58 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q63 Transfer.Prog.empty q159.k) q162) (Params.table._proof_4 q159) (fun i => ⟨⟨PUnit.unit, (q2 (q7.run (q14.run (q18.run
        (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))).toStationField⟩, (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run
        (q88.run (q119.run (q157.run (q165.run i))))))))))))))).L⟩) q166 (@Transfer.Prog.models_push _ _ _ q58 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q63 _ _ _ _ (@Transfer.Prog.models_empty q165.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q63 (snapshot._proof_1 q55) _ q175)) q183) :); have q251 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.1.1.2.K) (NF.kits q159.k) _ q159.kit _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run
        (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))).kit) q250 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_3 q55) _ q175) :);
        have q252 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (Params.mat q159) _ A _ (fun i => q68 (q78.run (q88.run (q119.run (q157.run (q165.run i)))))) q251 (Rep.reidx q186 q165) :);
        have q253 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.table._proof_5 q159 A) _ q252 :); have q254 := (@Transfer.Prog.models_push q165.stage ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) (fun ρ => Matrix (ρ.1.1.2.L × Arch ρ.1.1.2.K) (ρ.1.1.2.L × Arch ρ.1.1.2.K) ℤ) (Params.intGrid (cfg z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) q27 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q17 q26 (String z).val) q31) q199 (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run
        (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))⟩, q15 (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run
        (q157.run (q165.run i))))))))))))⟩, q24 (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))⟩) (fun i => Kit.table (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run
        (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))).kit (q68 (q78.run (q88.run (q119.run (q157.run (q165.run i))))))) q170 q253 :); have q255 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape.Hom ρ.1.2 ρ.2) (Input.Map q11 q198 q198) _ q244 _ (fun i => Production.Panel.strut (q24 (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))) (Kit.table (q2 (q7.run (q14.run
        (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))).kit (q68 (q78.run (q88.run (q119.run (q157.run (q165.run i)))))))) q249
        (Transfer.Prog.rep_read _ _ _ _ _ q243 _ q254) :); have q256 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map q11 b.R q198) _ f _ (fun i => q89 (q119.run (q157.run (q165.run i)))) q255
        (@Rep.reidx _ q91 _ f _ (@Rep.reidx _ q91 _ f _ (@Rep.reidx _ q91 _ f q89 q90 q119) q157) q165) :); have q257 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.knobs._proof_3 q11 b.R q198 q198 q244 f) _ q256 :);
        have q259 := (@Transfer.Prog.models_push q165.stage ((_ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) × Shape (Production.frame ρ.1.1.2).g) × Bundle
        (Production.frame ρ.1.1.1.2).C ρ.2) × ℝ) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.1.1.1.2) q91 (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) × Shape
        (Production.frame ρ.1.1.2).g) × Bundle (Production.frame ρ.1.1.1.2).C ρ.2) (fun ρ => ℝ) q108 (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) × Shape
        (Production.frame ρ.1.1.2).g) (fun ρ => Bundle (Production.frame ρ.1.1.1.2).C ρ.2) (Pool z b.R) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) (fun ρ =>
        Shape (Production.frame ρ.1.1.2).g) q40 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) q27 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Shape (Production.frame ρ.2).g) q17 q26 (String z).val) q31) b.R.val) b.x) q153) q258 ((fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run
        (q157.run (q165.run i))))))))))))))⟩, q15 (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))⟩, q24 (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run
        (q88.run (q119.run (q157.run (q165.run i))))))))))⟩, q38 (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))⟩, q47 (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i)))))))⟩, (q2
        (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))).bar ^ 2 * Nat.cast (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run
        (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))).dial.n + (rowHt (q68 (q78.run (q88.run (q119.run (q157.run (q165.run i)))))) + Nat.cast 2 * Kit.surcharge (q2 (q7.run (q14.run (q18.run (q23.run
        (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))).kit)⟩ : (ShelfModel.Sample → (_ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) × Shape (Production.frame ρ.1.1.2).g) × Bundle (Production.frame ρ.1.1.1.2).C ρ.2) × ℝ)) :) (fun i => Production.Panel.strut (q24 (q32.run (q37.run (q46.run (q49.run (q67.run
        (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))) (Kit.table (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))).kit (q68
        (q78.run (q88.run (q119.run (q157.run (q165.run i))))))) ∘ₗ q89 (q119.run (q157.run (q165.run i)))) q197 q257 :); have q260 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Panel.Tight ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q259 :);
        have q261 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q40 _ b.R.val _ (fun i => q38 (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))) q168 q171 :);
        have q262 := (Rep.reidx (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _ q98 q119) q157) q165 :); have q263 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q47 (q49.run
        (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i)))))))) q261 q262 :); have q264 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.2).g) q17 _ ((String z).val) _ (fun i => q15 (q18.run (q23.run
        (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))) q263 q167 :); have q268 := (Transfer.Prog.models_push _ (fun ρ => Production.Panel ρ.1.1.1.2 ρ.2) q27 _ (thePanel.match_1
        (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q17 q26 (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Production.soloPanel ρ.2) q26 (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q17 q26 (@Subtype.val (NSA.Obj.El q17) (fun (a : NSA.Obj.El q17) => Input.Active q11 a)
        (Playhouse.wire q5 z.v Rack.solo)))) q265) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun
        (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2
        (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) =>
        Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) q6) (@Subtype.val (NSA.Obj.El q17) (fun
        (a : NSA.Obj.El q17) => Input.Active q11 a) (Playhouse.wire q5 z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) q17 (Transfer.Prog.push (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) q26 (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El q17) (fun
        (a : NSA.Obj.El q17) => Input.Active q11 a) (Playhouse.wire q5 z.v Rack.big))) q266) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) =>
        Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q17 q26 (@Subtype.val
        (NSA.Obj.El q17) (fun (a : NSA.Obj.El q17) => Input.Active q11 a) (Playhouse.wire q5 z.v Rack.big)))) q267) _ (fun i => q24 (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run
        (q165.run i))))))))))) q264 (@Rep.reidx _ q27 _ q31 _ (@Rep.reidx _ q27 _ q31 _ (@Rep.reidx _ q27 _ q31 _ q95 q119) q157) q165) :); have q269 := (@Transfer.Prog.models_push q165.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) × Shape (Production.frame ρ.1.1.2).g) × Production.Panel ρ.1.1.1.2 ρ.2) (fun ρ =>
        Shape.Hom ρ.1.1.1.2 ρ.1.2) q91 (Transfer.Prog.push (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => @Bundle (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2)
        fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => @Bundle (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2) => Shape (Production.frame ρ.1.1.2).g) (fun
        (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => @Bundle (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2) fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => @Bundle (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2) => Shape (Production.frame ρ.1.1.2).g) =>
        Production.Panel ρ.1.1.1.2 ρ.2) q27 (Transfer.Prog.push (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => @Bundle (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2)
        (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => @Bundle (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2) => Shape (Production.frame ρ.1.1.2).g) q17
        (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => @Bundle (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2) (Pool z (@R z b))
        (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q40 q26 (@Subtype.val (NSA.Obj.El q40) (fun
        (a : NSA.Obj.El q40) => Input.Active (feed z) a) (@R z b))) (@x z b)) (@Subtype.val (NSA.Obj.El q17) (fun (a : NSA.Obj.El q17) => Input.Active q11 a) (String z))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El
        (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q17 q26 (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) q26
        (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q17 q26 (@Subtype.val (NSA.Obj.El q17) (fun (a : NSA.Obj.El q17) => Input.Active q11 a) (Playhouse.wire q5 z.v Rack.solo)))) q265) fun
        (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun
        (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2
        (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) =>
        Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) q6) (@Subtype.val (NSA.Obj.El q17) (fun
        (a : NSA.Obj.El q17) => Input.Active q11 a) (Playhouse.wire q5 z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) q17 (Transfer.Prog.push (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) q26 (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El q17) (fun
        (a : NSA.Obj.El q17) => Input.Active q11 a) (Playhouse.wire q5 z.v Rack.big))) q266) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) =>
        Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q17 q26 (@Subtype.val
        (NSA.Obj.El q17) (fun (a : NSA.Obj.El q17) => Input.Active q11 a) (Playhouse.wire q5 z.v Rack.big)))) q267)) q258 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run
        (q88.run (q119.run (q157.run (q165.run i))))))))))))))⟩, q38 (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))⟩, q47 (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i)))))))⟩, q15
        (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))⟩, q24 (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run
        (q165.run i))))))))))⟩) (fun i => Production.Panel.strut (q24 (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))) (Kit.table (q2 (q7.run (q14.run (q18.run (q23.run (q32.run
        (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))).kit (q68 (q78.run (q88.run (q119.run (q157.run (q165.run i))))))) ∘ₗ q89 (q119.run (q157.run (q165.run i)))) q268 q257 :);
        have q270 := (Transfer.Prog.rep_read _ _ _ _ _ (@dye._proof_1 z b q258) _ q269 :); have q272 := (Transfer.Prog.models_push _ (fun ρ => StationField) q63 _ ((cfg z).k) _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q32.run
        (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))).toStationField) (@Transfer.Prog.models_empty q165.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q63 (snapshot._proof_1 q55) _ q175) :);
        have q273 := (Transfer.Prog.models_push _ (fun ρ => Type) q58 _ ((cfg z).L) _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run
        (q165.run i))))))))))))))).L) q272 q183 :); have q274 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (Params.mat (cfg z)) _ A _ (fun i => q68 (q78.run (q88.run (q119.run (q157.run (q165.run i)))))) q273
        (Rep.reidx q186 q165) :); have q275 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.vert._proof_1 (cfg z) A) _ q274 :); have q276 := (@Transfer.Prog.models_push q165.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) × Shape (Production.frame ρ.1.1.2).g) × Production.Panel ρ.1.1.1.2 ρ.2) (fun ρ => Gal(ρ.1.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.1.2.L ρ.1.1.1.1.2.L ρ.1.1.1.1.2.K)
        (Playhouse.Col q5) (Transfer.Prog.push (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => @Bundle (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2) fun
        (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => @Bundle (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2) => Shape (Production.frame ρ.1.1.2).g) (fun
        (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => @Bundle (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2) fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => @Bundle (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2) => Shape (Production.frame ρ.1.1.2).g) =>
        Production.Panel ρ.1.1.1.2 ρ.2) q27 (Transfer.Prog.push (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => @Bundle (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2)
        (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => @Bundle (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2) => Shape (Production.frame ρ.1.1.2).g) q17
        (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => @Bundle (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2) (Pool z (@R z b))
        (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q40 q26 (@Subtype.val (NSA.Obj.El q40) (fun
        (a : NSA.Obj.El q40) => Input.Active (feed z) a) (@R z b))) (@x z b)) (@Subtype.val (NSA.Obj.El q17) (fun (a : NSA.Obj.El q17) => Input.Active q11 a) (String z))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El
        (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q17 q26 (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) q26
        (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q17 q26 (@Subtype.val (NSA.Obj.El q17) (fun (a : NSA.Obj.El q17) => Input.Active q11 a) (Playhouse.wire q5 z.v Rack.solo)))) q265) fun
        (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun
        (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2
        (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) =>
        Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) q6) (@Subtype.val (NSA.Obj.El q17) (fun
        (a : NSA.Obj.El q17) => Input.Active q11 a) (Playhouse.wire q5 z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) q17 (Transfer.Prog.push (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) q26 (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El q17) (fun
        (a : NSA.Obj.El q17) => Input.Active q11 a) (Playhouse.wire q5 z.v Rack.big))) q266) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) =>
        Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q17 q26 (@Subtype.val
        (NSA.Obj.El q17) (fun (a : NSA.Obj.El q17) => Input.Active q11 a) (Playhouse.wire q5 z.v Rack.big)))) q267)) (Params.vert (cfg z) A) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run
        (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))⟩, q38 (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))⟩, q47 (q49.run (q67.run (q78.run (q88.run (q119.run
        (q157.run (q165.run i)))))))⟩, q15 (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))⟩, q24 (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run
        (q119.run (q157.run (q165.run i))))))))))⟩) (fun i x => q68 (q78.run (q88.run (q119.run (q157.run (q165.run i)))))) q268 q275 :); have q277 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.2) q91 _ f _ (fun i => q89
        (q119.run (q157.run (q165.run i)))) q268 (@Rep.reidx _ q91 _ f _ (@Rep.reidx _ q91 _ f _ (@Rep.reidx _ q91 _ f q89 q90 q119) q157) q165) :); have q278 := (Transfer.Prog.rep_read _ _ _ _ _ (@dye._proof_1 z b f) _ q277 :);
        have q279 := (@Transfer.Prog.models_push q165.stage ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) × Shape
        (Production.frame ρ.1.1.2).g) × Production.Panel ρ.1.1.1.2 ρ.2) × (Gal(ρ.1.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.1.2.L ρ.1.1.1.1.2.L ρ.1.1.1.1.2.K)) (fun (ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) × Shape (Production.frame ρ.1.1.2).g) × Production.Panel ρ.1.1.1.2 ρ.2) × (Gal(ρ.1.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.1.2.L ρ.1.1.1.1.2.L ρ.1.1.1.1.2.K)) => @StdWire.G
        ({ G := Production.Panel.Swab ρ.1.1.1.2 ρ.1.2, group := Pi.addCommGroup })) (Wire.G (Swab b)) (Transfer.Prog.push (@Sigma (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => @Bundle (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => @Bundle
        (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2) => Shape (Production.frame ρ.1.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => @Bundle
        (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => @Bundle (Production.frame ρ.1.2).g
        (Production.frame ρ.1.2).C ρ.2) => Shape (Production.frame ρ.1.1.2).g) => Production.Panel ρ.1.1.1.2 ρ.2) (fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => @Bundle (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => @Bundle
        (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2) => Shape (Production.frame ρ.1.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => @Bundle
        (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => @Bundle (Production.frame ρ.1.2).g
        (Production.frame ρ.1.2).C ρ.2) => Shape (Production.frame ρ.1.1.2).g) => Production.Panel ρ.1.1.1.2 ρ.2) => @AlgEquiv Rat ρ.1.1.1.1.2.K ρ.1.1.1.1.2.K Rat.commSemiring (@DivisionSemiring.toSemiring ρ.1.1.1.1.2.K
        (@Semifield.toDivisionSemiring ρ.1.1.1.1.2.K (@Field.toSemifield ρ.1.1.1.1.2.K ρ.1.1.1.1.2.field))) (@DivisionSemiring.toSemiring ρ.1.1.1.1.2.K (@Semifield.toDivisionSemiring ρ.1.1.1.1.2.K
        (@Field.toSemifield ρ.1.1.1.1.2.K ρ.1.1.1.1.2.field))) (@DivisionRing.toRatAlgebra ρ.1.1.1.1.2.K (@Field.toDivisionRing ρ.1.1.1.1.2.K ρ.1.1.1.1.2.field) (belt._proof_1 ρ)) (@DivisionRing.toRatAlgebra ρ.1.1.1.1.2.K
        (@Field.toDivisionRing ρ.1.1.1.1.2.K ρ.1.1.1.1.2.field) (belt._proof_1 ρ)) → Matrix ρ.1.1.1.1.2.L ρ.1.1.1.1.2.L ρ.1.1.1.1.2.K) (Playhouse.Col q5) (Transfer.Prog.push (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) => @Bundle (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => @Bundle (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2) => Shape (Production.frame ρ.1.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => @Bundle (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => @Bundle
        (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2) => Shape (Production.frame ρ.1.1.2).g) => Production.Panel ρ.1.1.1.2 ρ.2) q27 (Transfer.Prog.push (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => @Bundle (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => @Bundle
        (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2) => Shape (Production.frame ρ.1.1.2).g) q17 (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => @Bundle
        (Production.frame ρ.1.2).g (Production.frame ρ.1.2).C ρ.2) (Pool z (@R z b)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) q40 q26 (@Subtype.val (NSA.Obj.El q40) (fun (a : NSA.Obj.El q40) => Input.Active (feed z) a) (@R z b))) (@x z b)) (@Subtype.val (NSA.Obj.El q17) (fun (a : NSA.Obj.El q17) => Input.Active q11 a) (String z)))
        (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q17 q26 (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) =>
        Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Production.soloPanel ρ.2) q26 (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q17 q26 (@Subtype.val (NSA.Obj.El q17) (fun (a : NSA.Obj.El q17) =>
        Input.Active q11 a) (Playhouse.wire q5 z.v Rack.solo)))) q265) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery)
        (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery)
        (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery)
        (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery)
        (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) =>
        Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g)
        (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2))
        (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) q6)
        (@Subtype.val (NSA.Obj.El q17) (fun (a : NSA.Obj.El q17) => Input.Active q11 a) (Playhouse.wire q5 z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) q17
        (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) q26 (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))))
        (@Subtype.val (NSA.Obj.El q17) (fun (a : NSA.Obj.El q17) => Input.Active q11 a) (Playhouse.wire q5 z.v Rack.big))) q266) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) q17 q26 (@Subtype.val (NSA.Obj.El q17) (fun (a : NSA.Obj.El q17) => Input.Active q11 a) (Playhouse.wire q5 z.v Rack.big)))) q267)) (Params.vert (cfg z) A)) (dye b f) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q7.run
        (q14.run (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))))⟩, q38 (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))⟩, q47
        (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i)))))))⟩, q15 (q18.run (q23.run (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))))⟩, q24 (q32.run (q37.run
        (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))⟩, fun x => q68 (q78.run (q88.run (q119.run (q157.run (q165.run i)))))⟩) (fun i => Production.Panel.dye (q47 (q49.run (q67.run (q78.run (q88.run
        (q119.run (q157.run (q165.run i)))))))) (q24 (q32.run (q37.run (q46.run (q49.run (q67.run (q78.run (q88.run (q119.run (q157.run (q165.run i))))))))))) (q89 (q119.run (q157.run (q165.run i))))) q276 q278 :);
        have q280 := (Transfer.tr_eq _ _ (dye b q258) (belt b (Params.vert (cfg z) A) (dye b f)) _ _ q270 (Transfer.Prog.rep_read _ _ _ _ _ q271 _ q279) :); have q281 := (Transfer.tr_and (Tight b q153 q258) _ _ _ q260 q280 :);
        have q285 := (fun (q282 : ShelfModel.Sample) => have q283 := (q79 (q88.run (q119.run (q157.run (q165.run q282)))) :); (q0 _ _ _ _ _ q283 (q120 (q157.run (q165.run q282))) (q158 (q165.run q282)) (q166 q282) :) :);
        (Transfer.doneBase q165.stage _ (Transfer.finish _ _ q281 q285) :) :); (Transfer.dischargeProof _ _ _ (id (Params.table._proof_4 q159)) _ (Transfer.tr_fact (IsHFinite q162) _ q164) q287 :) :);
        (Transfer.dischargeProof _ _ _ t _ q156 q289 :) :); (Transfer.dischargeProof _ _ _ h _ q118 q290 :) :); (Transfer.discharge _ _ q91 _ _ q87 q291 :) :); (Transfer.dischargeProof _ _ _ p _ q77 q292 :) :); (Transfer.discharge _ _
        (Params.mat (cfg z)) _ _ q66 q293 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q47 q47 q48 q48) q295 :) :); (Transfer.discharge _ _ (Pool z b.R) _ _ q45 q297 :) :);
        (Transfer.discharge _ _ q40 _ _ q36 q298 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q24 q24 q25 q25) q299 :) :); (Transfer.discharge _ _ _ _ _ q22 q301 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ q17 _ _ _ q15 q15 q16 q16) q302 :) :); (Transfer.discharge _ _ q17 _ _ q13 q304 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q305 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q307 :)
      exact Transfer.doneClose _ _ q309); clear A f ok h lo t p; intro P S F capture x A p f h t capture)
  exact F.dye_track h p t
