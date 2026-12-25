-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Masks
public import OAI.NumberTheory.EllipticRank.Ambient.Offers.HouseFull

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] snapshot

namespace Advert
variable {z : Playhouse} (f : Advert z)

def AllClear := Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) (fun ρ => Flyer.room (delta% ρ.2) 1 (delta% ρ.2).y) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer
  (delta% ρ.2).toScenery) (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) f)

def cash := f.y*f.s.nu + z.coeff*f.s.self

variable {f} in
lemma Fit.cash (fit : f.Fit) : StageSize.R.Mod f.cash := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Q 300000000
   let q6 := Tropic.Step.zero q4
   have q8 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q6 q5) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q5 true q2)
   let q9 := Scale.v StageSize.R
   let q10 := Tropic.Step.one q4
   have q11 := Tropic.Step.cmp_link q4 q9 q5 q10 (@And.right _ _ (@QS_cmp _)) q8
   let q12 := Slot.nu (s f)
   let q13 := y f * q12
   let q14 := Slot.self (s f)
   let q15 := Playhouse.coeff z * q14
   let q16 := q13 + q15
   let q17 := Slot.t (s f)
   have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q19 := q17 * 2
   let q20 := q19 / Slot.a (s f)
   let q21 := q17 * q20
   let q22 := Tropic.Op.sub q4 q14 q21
   let q23 := Slot.I (s f)
   let q24 := HB.ell q23
   let q25 := q17 * Slot.ell (s f)
   let q26 := Slot.mu (s f) / Slot.a (s f)
   let q27 := Tropic.Op.sub q4 q12 q26
   let q28 := HB.a q23
   let q29 : (Tropic.Basis q4) := { base := 31, env := Tropic.fork q4 12 (Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q16) fun h => Playhouse.coeff z)) (Tropic.fork q4 3 (fun h => q14)
                                      (Tropic.fork q4 4 (fun h => q15) fun h => (Slot.a (s f))⁻¹))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => q17) (Tropic.fork q4 7 (fun h => q19) fun h => q20)) (Tropic.fork q4 10 (Tropic.fork q4 9
                                      (fun h => q21) fun h => q22) (Tropic.fork q4 11 (fun h => q13) fun h => y f)))) (Tropic.fork q4 19 (Tropic.fork q4 15 (Tropic.fork q4 13 (fun h => q12) (Tropic.fork q4 14 (fun h => q24) fun h => q25))
     (Tropic.fork q4 17 (Tropic.fork q4 16 (fun h => q26) fun h => Tropic.Op.sub q4 q10 q24) (Tropic.fork q4 18 (fun h => q27) fun h => Tropic.Op.sub q4 (Slot.mu (s f) / Slot.b (s f)) q12))) (Tropic.fork q4 22 (Tropic.fork q4 20 (fun h =>
     Slot.mu (s f) / Slot.b (s f)) (Tropic.fork q4 21 (fun h => Tropic.Op.sub q4 (HB.b q23) q28) fun h => q28)) (Tropic.fork q4 24 (Tropic.fork q4 23 (fun h => HB.b q23) fun h => q17 * q12 / 2) (Tropic.fork q4 25 (fun h => q17 * q12)
     fun h => Tropic.Op.sub q4 (q17 * q12 / 2) q14)))) }
   have q30 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q29 0 q10 31 rfl rfl)
   have q31 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q30)
   have q32 := Tropic.spot_intro q4 q29 2 (Playhouse.coeff z) 31 rfl rfl
   let q34 := Tropic.Step.two q4
   have q35 := Tropic.Lin.ofZero _ _ false q16 _ (@Tropic.Lin.rzNeg q4 q29 _ (@Tropic.Lin.radd q4 q29 q13 _ (@Tropic.spot_intro q4 q29 11 q13 31 rfl rfl) q15 _ (Tropic.spot_intro q4 q29 4 q15 31 rfl rfl) q16 _
     (Tropic.spot_intro q4 q29 1 q16 31 rfl rfl) rfl))
   have q39 := Tropic.Mag.times _ _ _ _ q31 3
   have q41 := Tropic.spot_intro q4 q29 5 ((Slot.a (s f))⁻¹) 31 rfl rfl
   have q42 := And.left (@And.right _ _ (@And.left _ _ (@regional z f fit)))
   have q45 := fun (q43 : Tropic.Good q4 false false (Slot.a (s f))⁻¹) => @Iff.mp (0 < q28) (¬Tropic.Good q4 true true q28) (Tropic.Op.ltNot q4 q6 q28) (HB.a_pos q23) (@Iff.mp _ _ (@Tropic.Step.inv_good q4 q28 _ rfl _ _)
     (@Tropic.Step.of_zero q4 _ _ q43))
   have q46 := Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ (Tropic.spot_intro q4 q29 0 q10 31 rfl rfl) q42 q45 (Tropic.Mag.rootMark q4 q9)
   have q47 := And.right (@And.right _ _ (@And.left _ _ (@regional z f fit)))
   have q50 := fun (q48 : Tropic.Good q4 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q4 true true q17) (Tropic.Op.ltNot q4 q6 q17) (Slot.t_pos (s f)) (Tropic.Step.of_zero q4 q17 true q48)
   have q51 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q29 6 q17 31 rfl rfl) _ _ (Tropic.spot_intro q4 q29 0 q10 31 rfl rfl) q47 q50 (Tropic.Mag.rootMark q4 q9)
   have q60 := fun (q58 : Tropic.Good q4 false false q24) => @Iff.mp (0 < q24) (¬Tropic.Good q4 true true q24) (Tropic.Op.ltNot q4 q6 q24) (HB.ell_pos q23) (Tropic.Step.of_zero q4 q24 true q58)
   have q61 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q29 6 q17 31 rfl rfl) _ _ (Tropic.spot_intro q4 q29 14 q24 31 rfl rfl) _ _ (Tropic.spot_intro q4 q29 15 q25 31 rfl rfl) rfl (Tropic.Step.prod_nz q4 q17 q24 q25 rfl q50 q60)
   have q62 := Tropic.Step.prod_nz _ q25 _ q26 (Tropic.Op.divRow q4 q25 q28) (Tropic.Step.prod_nz q4 q17 q24 q25 rfl q50 q60) q45
   have q63 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q29 15 q25 31 rfl rfl) _ _ q41 _ _ (Tropic.spot_intro q4 q29 16 q26 31 rfl rfl) (Tropic.Op.divRow q4 q25 q28) q62
   have q65 := Tropic.Mag.ofUnit _ _ q9 _ q63
   have q66 := Tropic.Mag.ofUnit _ _ q9 _ q61
   have q69 := Tropic.Lin.ofZero _ _ true q24 _ (@Tropic.Lin.rzNeg q4 q29 _ (@Tropic.Lin.radd q4 q29 _ _ (@Tropic.spot_intro q4 q29 17 _ 31 rfl rfl) q24 _ (Tropic.spot_intro q4 q29 14 q24 31 rfl rfl) q10 _
     (Tropic.spot_intro q4 q29 0 q10 31 rfl rfl) (@Tropic.Op.subRow q4 q10 q24)))
   have q73 := fun (q71 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q10 q24)) => @Iff.mp (q24 < 1) _ (Tropic.Op.ltNot q4 q24 q10) (Slot.ell_lt (s f)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q10 q24) (@Tropic.Step.sign_cover q4 _ q71))
   have q74 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro q4 q29 17 _ 31 rfl rfl) (Classical.byContradiction q73)
   have q77 := fun (q68 : ¬Tropic.Cmp q4 q34 q24 q10) => have q70 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q29 0 q10 31 rfl rfl) q68 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 0))) q70 (Tropic.Pack.spot (Nat.pow 31 17)) q74 :); (Tropic.Lin.finish q4 q29 true q24 true (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.spot_intro q4 q29 14 q24 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.spot (Nat.pow 31 17)))) (Tropic.Lin.plus _ _ _ _ _ q69 _ q75) 0
                                                                        (@Tropic.checked q4 q29 _ 31 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 q6 q24) (HB.ell_pos q23)) :)
   have q78 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q29 14 q24 31 rfl rfl) _ _ (Tropic.spot_intro q4 q29 0 q10 31 rfl rfl) (Classical.byContradiction q77) q60 (Tropic.Mag.twoMark q4 q9)
   have q80 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q4 q29 _ (@Tropic.Lin.radd q4 q29 q27 _ (Tropic.spot_intro q4 q29 18 q27 31 rfl rfl) q26 _ (Tropic.spot_intro q4 q29 16 q26 31 rfl rfl) q12 _
     (Tropic.spot_intro q4 q29 13 q12 31 rfl rfl) (@Tropic.Op.subRow q4 q12 q26)))
   have q97 := Tropic.Lin.ofZero _ _ true q27 _ (@Tropic.Lin.rzPlus q4 q29 _ (@Tropic.Lin.radd q4 q29 _ _ (@Tropic.spot_intro q4 q29 19 _ 31 rfl rfl) q12 _ (Tropic.spot_intro q4 q29 13 q12 31 rfl rfl) _ _
     (@Tropic.spot_intro q4 q29 20 _ 31 rfl rfl) (@Tropic.Op.subRow q4 _ q12)) _ (@Tropic.Lin.radd q4 q29 q27 _ (Tropic.spot_intro q4 q29 18 q27 31 rfl rfl) q26 _ (Tropic.spot_intro q4 q29 16 q26 31 rfl rfl) q12 _
     (Tropic.spot_intro q4 q29 13 q12 31 rfl rfl) (@Tropic.Op.subRow q4 q12 q26)))
   have q98 := Tropic.spot_intro q4 q29 20 (Slot.mu (s f) / Slot.b (s f)) 31 rfl rfl
   have q102 := fun (q100 : ¬Tropic.Good q4 true false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q4 true true q17) (Tropic.Op.ltNot q4 q6 q17) (Slot.t_pos (s f)) (Tropic.Step.sign_cover _ _ q100)
   have q105 := fun (q103 : ¬Tropic.Good q4 true false q24) => @Iff.mp (0 < q24) (¬Tropic.Good q4 true true q24) (Tropic.Op.ltNot q4 q6 q24) (HB.ell_pos q23) (Tropic.Step.sign_cover _ _ q103)
   have q106 := Tropic.Step.prod_sign q4 q17 q24 q25 rfl false false (Classical.byContradiction q102) (Classical.byContradiction q105)
   let q108 := Tropic.Op.inv q4 (HB.b q23)
   have q109 := Tropic.Lin.ofZero _ _ true q28 _ (@Tropic.Lin.rzNeg q4 q29 _ (@Tropic.Lin.radd q4 q29 _ _ (@Tropic.spot_intro q4 q29 21 _ 31 rfl rfl) q28 _ (Tropic.spot_intro q4 q29 22 q28 31 rfl rfl) _ _
     (@Tropic.spot_intro q4 q29 23 _ 31 rfl rfl) (@Tropic.Op.subRow q4 _ q28)))
   have q110 := Tropic.spot_intro q4 q29 23 (HB.b q23) 31 rfl rfl
   have q111 := Tropic.Step.inv_good q4 (HB.b q23) q108 rfl true true
   have q115 := fun (q113 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (HB.b q23) q28)) => Iff.mp (Tropic.Op.ltNot q4 q28 (HB.b q23)) (HB.lt q23) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q28) (@Tropic.Step.sign_cover q4 _ q113))
   have q116 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (@Tropic.spot_intro q4 q29 21 _ 31 rfl rfl) (Classical.byContradiction q115)
   have q119 := fun (q107 : ¬Tropic.Good q4 true false q108) => have q112 := (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q110 (Iff.mp q111 (Tropic.Step.sign_cover _ _ q107)) :); have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 23))) q112 (Tropic.Pack.spot (Nat.pow 31 21)) q116 :); (Tropic.Lin.finish q4 q29 true q28 true (Tropic.Pack.spot (Nat.pow 31 22)) (Tropic.spot_intro q4 q29 22 q28 31 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 21)) (Tropic.Pack.spot (Nat.pow 31 22))) (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 31 23))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23))) (Tropic.Pack.spot (Nat.pow 31 21))))
                                                                                             (Tropic.Lin.plus _ _ _ _ _ q109 _ q117) 0 (@Tropic.checked q4 q29 _ 31 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 q6 q28) (HB.a_pos q23)) :)
   have q120 := Tropic.Step.prod_sign q4 q25 q108 (Slot.mu (s f) / Slot.b (s f)) (Tropic.Op.divRow q4 q25 (HB.b q23)) false false q106 (Classical.byContradiction q119)
   have q121 := fun (q99 : Tropic.Promo q4 false q27 (Slot.mu (s f) / Slot.b (s f))) => Tropic.Step.promo_sign _ _ _ _ q99 q120
   have q122 := Tropic.Lin.plus _ _ _ _ _ q97 (Tropic.Pack.spot (Nat.pow 31 20)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q98 q121)
   have q123 := Tropic.spot_intro q4 q29 19 (Tropic.Op.sub q4 (Slot.mu (s f) / Slot.b (s f)) q12) 31 rfl rfl
   have q124 := Tropic.Op.leSub q4 (Slot.mu (s f) / Slot.b (s f)) q12
   have q125 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Slot.mu (s f) / Slot.b (s f)) q12)) q124 (@And.left _ _ (@Slot.nu_bounds _))
   have q157 := Tropic.spot_intro q4 q29 25 (q17 * q12) 31 rfl rfl
   have q158 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro q4 q29 24 _ 31 rfl rfl) _ _ q157 _ _ (@Tropic.Op.scaleMul q4 _ _ _ 2 1 (@Tropic.Op.flipMul q4 _ _ _ (@Tropic.Op.divRow q4 _ _)) (@Tropic.Op.scaleInv q4 _ 0 1
     (@Tropic.Op.castRow q4 2)))
   have q159 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q4 q29 _ (@Tropic.Lin.radd q4 q29 _ _ (@Tropic.spot_intro q4 q29 26 _ 31 rfl rfl) q14 _ (Tropic.spot_intro q4 q29 3 q14 31 rfl rfl) _ _ (@Tropic.spot_intro q4 q29 24 _ 31 rfl rfl)
     (@Tropic.Op.subRow q4 _ q14)) 2) _ (@Tropic.Lin.rzTimes q4 q29 _ (@Tropic.Lin.radd q4 q29 q22 _ (Tropic.spot_intro q4 q29 10 q22 31 rfl rfl) q21 _ (@Tropic.spot_intro q4 q29 9 q21 31 rfl rfl) q14 _
     (Tropic.spot_intro q4 q29 3 q14 31 rfl rfl) (@Tropic.Op.subRow q4 q14 q21)) 2)
   have q160 := Tropic.Lin.ofZero _ _ true q22 _ (Tropic.Lin.rzPlus _ _ _ q158 _ q159)
   have q163 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 20)) (Tropic.Lin.ofGood _ _ _ q12 false _ _ q98 q120) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19))) (@Tropic.Lin.ofGood q4 q29 _ q12 _ _ _ q123 q125)
   have q164 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q29 _ q12 _ (@Tropic.Lin.radd q4 q29 _ _ q123 q12 _ (Tropic.spot_intro q4 q29 13 q12 31 rfl rfl) _ _ q98 (@Tropic.Op.subRow q4 _ q12))) _ q163
   have q166 := fun (q162 : ¬Tropic.Good q4 true false q12) => Tropic.Lin.finish q4 q29 true q12 false (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.spot_intro q4 q29 13 q12 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 31 19)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 20)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 19))))) q164 0 (@Tropic.checked q4 q29 _ 31 rfl rfl) q162
   have q167 := Tropic.Step.prod_sign q4 q17 q12 (q17 * q12) rfl false false (Classical.byContradiction q102) (Classical.byContradiction q166)
   have q168 := fun (q161 : Tropic.Promo q4 false q22 (q17 * q12)) => Tropic.Step.promo_sign _ _ _ _ q161 q167
   have q169 := Tropic.Lin.plus _ _ _ _ _ q160 (Tropic.Pack.spot (Nat.pow 31 25)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q157 q168)
   have q170 := Tropic.spot_intro q4 q29 26 (Tropic.Op.sub q4 (q17 * q12 / 2) q14) 31 rfl rfl
   have q171 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (q17 * q12 / 2) q14)) (@Tropic.Op.leSub q4 _ q14) (@And.left _ _ (@Slot.self_bounds _))
   have q172 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 26))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q170 q171) 2
   have q193 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul q4 q17 2 q19 rfl) (Tropic.Op.castRow q4 2)
   have q194 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q29 7 q19 31 rfl rfl) _ _ (Tropic.spot_intro q4 q29 6 q17 31 rfl rfl) _ _ q193
   have q195 := Tropic.Lin.ofZero _ _ false q19 _ (Tropic.Lin.rzNeg _ _ _ q194)
   have q235 := Tropic.checked q4 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 31 6)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) 1))) 31 rfl rfl
   have q242 := Tropic.checked q4 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) 3) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 6)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7))
     (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 10))))))))) 31 rfl rfl
   have q244 := fun (q1 : ¬Scale.Mod StageSize.R (Advert.cash f)) => have q139 := (fun (q36 : Tropic.Cmp q4 q34 q16 q13) => have q37 := (Tropic.Step.cmp_link _ _ _ _ q36 (Tropic.Step.cmp_z q4 q9 q16 q10 q1) :);
     have q38 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q29 12 (y f) 31 rfl rfl) _ _ (Tropic.spot_intro q4 q29 13 q12 31 rfl rfl) _ _ (Tropic.spot_intro q4 q29 11 q13 31 rfl rfl) rfl q37 :);
     have q40 := (Tropic.Mag.ofUnit _ _ q9 _ q38 :); have q54 := (fun (q52 : Tropic.Good q4 false false (y f)) => Tropic.Step.cmp_link _ _ _ _ q36 (Tropic.Step.cmp_z q4 q9 q16 q10 q1) (Tropic.Step.prod_left q4 (y f) q12 q13 rfl q52) :);
     have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q29 12 (y f) 31 rfl rfl) _ _ (Tropic.spot_intro q4 q29 0 q10 31 rfl rfl) (And.right (regional fit)) q54 (Tropic.Mag.rootMark q4 q9) :);
     have q56 := (Tropic.Mag.plus _ _ _ _ q46 _ (Tropic.Mag.plus _ _ _ _ q51 _ q55) :); have q57 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q39 _ q40) _ q56 :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q29 1 q16 31 rfl rfl) _ _ (Tropic.spot_intro q4 q29 11 q13 31 rfl rfl) q36 (Tropic.Step.cmp_z q4 q9 q16 q10 q1) (Tropic.Mag.twoMark q4 q9) :); have q67 := (Tropic.Mag.plus _ _ _ _ q65 _ q64 :); have q84 := (fun
     (q82 : Tropic.Good q4 false false q12) => Tropic.Step.cmp_link _ _ _ _ q36 (Tropic.Step.cmp_z q4 q9 q16 q10 q1) (Tropic.Step.prod_right q4 (y f) q12 q13 rfl q82) :); have q89 := (fun (q81 : Tropic.Cmp q4 q34 q12 q26) =>
     have q85 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q29 13 q12 31 rfl rfl) _ _ (Tropic.spot_intro q4 q29 16 q26 31 rfl rfl) q81 q84 (Tropic.Mag.twoMark q4 q9) :); have q86 := (Tropic.Mag.plus _ _ _ _ q64 _
     (Tropic.Mag.plus _ _ _ _ q78 _ q85) :); have q87 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q29 q9 _ q66 _ q65) _ q86 :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q29 0 q10 31 rfl rfl) _ _
     (Tropic.spot_intro q4 q29 1 q16 31 rfl rfl) q1 q11 _ (Tropic.Mag.plus _ _ _ _ q57 _ q87) (@Tropic.checked q4 q29 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q88 :) :); have q90 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q4 q29 16 q26 31 rfl rfl) q89 :); have q94 := (fun (q79 : ¬Tropic.Cmp q4 q34 q12 q27) => have q91 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q29 18 q27 31 rfl rfl) q79 :);
     have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 16)) q90 (Tropic.Pack.spot (Nat.pow 31 18)) q91 :); (Tropic.Lin.finish q4 q29 false q12 false (Tropic.Pack.spot (Nat.pow 31 13))
     (Tropic.spot_intro q4 q29 13 q12 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 18)) (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 13))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 18)))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q92) 0 (@Tropic.checked q4 q29 _ 31 rfl rfl) q84 :) :);
     have q95 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q29 13 q12 31 rfl rfl) _ _ (Tropic.spot_intro q4 q29 18 q27 31 rfl rfl) (Classical.byContradiction q94) q84 (Tropic.Mag.twoMark q4 q9) :); have q131 := (fun
     (q128 : Tropic.Good q4 true false q27) => have q129 := (Tropic.Step.sign_zero _ _ q128 (@Iff.mp _ _ (@Tropic.Op.leSub q4 q12 q26) (@And.right _ _ (@Slot.nu_bounds _))) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q94) q84 q129 :) :); have q133 := (fun (q96 : ¬Tropic.Cmp q4 q34 q27 q26) => have q126 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q29 16 q26 31 rfl rfl) q96 :);
     have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19))) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q123 q125) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))) q126 :);
     (Tropic.Lin.finish q4 q29 true q27 false (Tropic.Pack.spot (Nat.pow 31 18)) (Tropic.spot_intro q4 q29 18 q27 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 19)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 18)) (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 13))))) (Tropic.Pack.spot (Nat.pow 31 20))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16)))))
     (Tropic.Lin.plus _ _ _ _ _ q122 _ q127) 0 (@Tropic.checked q4 q29 _ 31 rfl rfl) q131 :) :); have q134 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q94) q84 :); have q135 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q29 18 q27 31 rfl rfl) _ _ (Tropic.spot_intro q4 q29 16 q26 31 rfl rfl) (Classical.byContradiction q133) q134 (Tropic.Mag.twoMark q4 q9) :); have q136 := (Tropic.Mag.plus _ _ _ _ q78 _
     (Tropic.Mag.plus _ _ _ _ q95 _ q135) :); have q137 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q66 _ q67) _ q136 :); have q138 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q29 0 q10 31 rfl rfl) _ _
     (Tropic.spot_intro q4 q29 1 q16 31 rfl rfl) q1 q11 _ (Tropic.Mag.plus _ _ _ _ q57 _ q137) (@Tropic.checked q4 q29 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q138 :) :); have q140 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q4 q29 11 q13 31 rfl rfl) q139 :); have q144 := (fun (q33 : ¬Tropic.Cmp q4 q34 q16 q15) => have q141 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q29 4 q15 31 rfl rfl) q33 :);
     have q142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 11)) q140 (Tropic.Pack.spot (Nat.pow 31 4)) q141 :); (Tropic.Lin.finish q4 q29 false q16 false (Tropic.Pack.spot (Nat.pow 31 1))
     (Tropic.spot_intro q4 q29 1 q16 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 4)))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q142) 0 (@Tropic.checked q4 q29 _ 31 rfl rfl) (Tropic.Step.cmp_z q4 q9 q16 q10 q1) :) :);
     have q145 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q144) (Tropic.Step.cmp_z q4 q9 q16 q10 q1) :); have q146 := (Tropic.Mag.ofMul _ _ _ _ q32 _ _ (Tropic.spot_intro q4 q29 3 q14 31 rfl rfl) _ _
     (Tropic.spot_intro q4 q29 4 q15 31 rfl rfl) rfl q145 :); have q147 := (Tropic.Mag.ofUnit _ _ q9 _ q146 :); have q151 := (fun (q148 : Tropic.Good q4 false false (Playhouse.coeff z)) => have q149 := (Tropic.Step.prod_left q4
     (Playhouse.coeff z) q14 q15 rfl q148 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q144) (Tropic.Step.cmp_z q4 q9 q16 q10 q1) q149 :) :); have q152 := (Tropic.Mag.weak _ _ _ q34 _ _ q32 _ _
     (Tropic.spot_intro q4 q29 0 q10 31 rfl rfl) (Playhouse.coefficient z) q151 (Tropic.Mag.twoMark q4 q9) :); have q153 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q29 q9 _ q51 2) _ q152 :); have q154 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q39 _ q147) _ (Tropic.Mag.plus _ _ _ _ q46 _ q153) :); have q183 := (fun (q180 : Tropic.Good q4 false false q14) => have q181 := (Tropic.Step.prod_right q4 (Playhouse.coeff z) q14 q15 rfl q180 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q144) (Tropic.Step.cmp_z q4 q9 q16 q10 q1) q181 :) :); have q190 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q29 1 q16 31 rfl rfl) _ _
     (Tropic.spot_intro q4 q29 4 q15 31 rfl rfl) (Classical.byContradiction q144) (Tropic.Step.cmp_z q4 q9 q16 q10 q1) (Tropic.Mag.twoMark q4 q9) :); have q208 := (fun (q178 : Tropic.Cmp q4 q34 q14 q21) => have q185 := (fun
     (q179 : Tropic.Good q4 false false q20) => Tropic.Step.cmp_link _ _ _ _ q178 q183 (Tropic.Step.prod_right q4 q17 q20 q21 rfl q179) :); have q186 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q29 7 q19 31 rfl rfl) _ _ q41 _ _
     (Tropic.spot_intro q4 q29 8 q20 31 rfl rfl) (Tropic.Op.divRow q4 q19 q28) q185 :); have q187 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q29 6 q17 31 rfl rfl) _ _ (Tropic.spot_intro q4 q29 8 q20 31 rfl rfl) _ _
     (Tropic.spot_intro q4 q29 9 q21 31 rfl rfl) rfl (Tropic.Step.cmp_link _ _ _ _ q178 q183) :); have q188 := (Tropic.Mag.ofUnit _ _ q9 _ q186 :); have q189 := (Tropic.Mag.ofUnit _ _ q9 _ q187 :); have q191 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q29 3 q14 31 rfl rfl) _ _ (Tropic.spot_intro q4 q29 9 q21 31 rfl rfl) q178 q183 (Tropic.Mag.twoMark q4 q9) :); have q201 := (fun (q198 : Tropic.Good q4 false false q19) =>
     have q199 := (Tropic.Step.prod_left q4 q19 ((Slot.a (s f))⁻¹) q20 (Tropic.Op.divRow q4 q19 q28) q198 :); (Tropic.Step.cmp_link _ _ _ _ q178 q183 (Tropic.Step.prod_right q4 q17 q20 q21 rfl q199) :) :); have q203 := (fun
     (q192 : ¬Tropic.Cmp q4 q34 q19 q17) => have q196 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q29 6 q17 31 rfl rfl) q192 :); have q197 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 6))) q196 2 :); (Tropic.Lin.finish q4 q29 false q19 true (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.spot_intro q4 q29 7 q19 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 31 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 6)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) 2)) (Tropic.Lin.plus _ _ _ _ _ q195 _ q197) 0
     (@Tropic.checked q4 q29 _ 31 rfl rfl) q201 :) :); have q204 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q29 7 q19 31 rfl rfl) _ _ (Tropic.spot_intro q4 q29 6 q17 31 rfl rfl) (Classical.byContradiction q203) q201
     (Tropic.Mag.twoMark q4 q9) :); have q205 := (Tropic.Mag.plus _ _ _ _ q190 _ (Tropic.Mag.plus _ _ _ _ q191 _ q204) :); have q206 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q188 _ q189) _ q205 :);
     have q207 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q29 0 q10 31 rfl rfl) _ _ (Tropic.spot_intro q4 q29 1 q16 31 rfl rfl) q1 q11 _ (Tropic.Mag.plus _ _ _ _ q154 _ q206) (@Tropic.checked q4 q29 _ 31 rfl rfl) :);
     (Tropic.Mag.finish _ _ q207 :) :); have q209 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q29 9 q21 31 rfl rfl) q208 :); have q214 := (fun (q177 : ¬Tropic.Cmp q4 q34 q14 q22) =>
     have q210 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q29 10 q22 31 rfl rfl) q177 :); have q211 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q209 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 10))) q210 :); have q212 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q29 _ q14 _ (@Tropic.Lin.radd q4 q29 q22 _ (Tropic.spot_intro q4 q29 10 q22 31 rfl rfl) q21 _
     (Tropic.spot_intro q4 q29 9 q21 31 rfl rfl) q14 _ (Tropic.spot_intro q4 q29 3 q14 31 rfl rfl) (@Tropic.Op.subRow q4 q14 q21))) _ q211 :); (Tropic.Lin.finish q4 q29 false q14 true (Tropic.Pack.spot (Nat.pow 31 3))
     (Tropic.spot_intro q4 q29 3 q14 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))) q212 0 (@Tropic.checked q4 q29 _ 31 rfl rfl) q183 :) :); have q217 := (fun
     (q176 : Tropic.Good q4 true false q22) => have q215 := (Tropic.Step.sign_zero _ _ q176 (@Iff.mp _ _ (@Tropic.Op.leSub q4 q14 q21) (@And.right _ _ (@Slot.self_bounds _))) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q214) q183 q215 :) :); have q219 := (fun (q156 : ¬Tropic.Promo q4 true q22 q21) => have q173 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q29 9 q21 31 rfl rfl) q156 :);
     have q174 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q173 2 :); have q175 := (Tropic.Lin.plus _ _ _ _ _ q169 _ (Tropic.Lin.plus _ _ _ _ _ q172 _ q174) :); (Tropic.Lin.finish q4 q29 true q22 false
     (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.spot_intro q4 q29 10 q22 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 24)) 2) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 25)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 26)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 24)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) 2)))
     (Tropic.Pack.spot (Nat.pow 31 25))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 26))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) 2))) q175 1
     (@Tropic.checked q4 q29 _ 31 rfl rfl) q217 :) :); have q220 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q219) :); have q221 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q214) q183 :); have q223 := (fun
     (q155 : Tropic.Good q4 false false q20) => Tropic.Step.cmp_link _ q34 _ _ q220 q221 (Tropic.Step.prod_right q4 q17 q20 q21 rfl q155) :); have q224 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q29 7 q19 31 rfl rfl) _ _ q41 _ _
     (Tropic.spot_intro q4 q29 8 q20 31 rfl rfl) (Tropic.Op.divRow q4 q19 q28) q223 :); have q225 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q29 q9 _ (@Tropic.Mag.ofMul q4 q29 q17 _ (Tropic.spot_intro q4 q29 6 q17 31 rfl rfl) q20 _
     (Tropic.spot_intro q4 q29 8 q20 31 rfl rfl) q21 _ (Tropic.spot_intro q4 q29 9 q21 31 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q34 q22 q21 q220 q221))) _ q190 :); have q226 := (Tropic.Mag.ofUnit _ _ q9 _ q224 :);
     have q227 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q29 3 q14 31 rfl rfl) _ _ (Tropic.spot_intro q4 q29 10 q22 31 rfl rfl) (Classical.byContradiction q214) q183 (Tropic.Mag.twoMark q4 q9) :); have q232 := (fun
     (q229 : Tropic.Good q4 false false q19) => have q230 := (Tropic.Step.prod_left q4 q19 ((Slot.a (s f))⁻¹) q20 (Tropic.Op.divRow q4 q19 q28) q229 :); (Tropic.Step.cmp_link _ q34 _ _ q220 q221
     (Tropic.Step.prod_right q4 q17 q20 q21 rfl q230) :) :); have q237 := (fun (q228 : ¬Tropic.Cmp q4 q34 q19 q17) => have q233 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q29 6 q17 31 rfl rfl) q228 :);
     have q234 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) q233 2 :); (Tropic.Lin.finish q4 q29 false q19 true (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.spot_intro q4 q29 7 q19 31 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 6)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 6))) 2)) (Tropic.Lin.plus _ _ _ _ _ q195 _ q234) 0 q235 q232 :) :); have q238 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q29 7 q19 31 rfl rfl) _ _ (Tropic.spot_intro q4 q29 6 q17 31 rfl rfl)
     (Classical.byContradiction q237) q232 (Tropic.Mag.twoMark q4 q9) :); have q239 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q4 q29 10 q22 31 rfl rfl) _ _ (Tropic.spot_intro q4 q29 9 q21 31 rfl rfl) q220 q221
     (Tropic.Mag.twoMark q4 q9) :); have q240 := (Tropic.Mag.plus _ _ _ _ q227 _ (Tropic.Mag.plus _ _ _ _ q238 _ q239) :); have q241 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q226 _ q225) _ q240 :);
     have q243 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q29 0 q10 31 rfl rfl) _ _ (Tropic.spot_intro q4 q29 1 q16 31 rfl rfl) q1 q11 _ (Tropic.Mag.plus _ _ _ _ q154 _ q241) q242 :); (Tropic.Mag.finish _ _ q243 :)
   exact Classical.byContradiction q244)

def Saves (p : HPrime) (r : ℝˢ) :=
  Transfer.Prog.readProp ((_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) × Nat.Primes) × ℝ) (fun ρ => Flyer.cash (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
    ((_ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) × Nat.Primes) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) (fun ρ => Nat.Primes) hPrimes
    (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer (delta% ρ.2).toScenery) (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) f) p) r)

/-- Voucher savings totalling `d`, with width and divisibility conditions.
Uses `Flyer.cash`, not `Advert.cash` (the cash budget). -/
def Discount (d : ℝˢ) :=
  Transfer.Prog.readProp ((_ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) × ℝ) (fun (ρ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) × ℝ) =>
    ∃ (save : Nat.Primes → ℝ), (∀ p ∈ (delta% (delta% (delta% ρ.1).1).2).primes, Flyer.cash (delta% (delta% ρ.1).2) p (save p)) ∧ (delta% ρ.2) = ∑ p ∈ (delta% (delta% (delta% ρ.1).1).2).primes, save p) (Transfer.Prog.push
    ((ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun
    (ρ : (_ : PUnit.{1}) × Production) => Flyer (delta% ρ.2).toScenery) (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) f) d)

variable [z.OffBook] {f}

theorem direct [PrismAPI] (fit : f.Fit) (a : f.clear) (y : 1 ≤ f.y) :
    f.Stock f.earn f.cash := by
  have b : f.Backed (z.rods * (f.vsum + (f.vo - z.tax f.s 1)))
      (z.rods * z.due f.s f.vo 0) := by
    have g := z.score
    have m := z.order_pos f.s
    have n := z.wax.1
    have v : 0 ≤ f.vo := by (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 _
                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                             let q5 := Tropic.Step.one q4
                             let q6 : (Hy ℝ) := hnatCast (Playhouse.n z)
                             have q7 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => vo f / q6 - Advert.y f) fun h => q5) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 q5 (Advert.y f))
                               (Tropic.fork q4 3 (fun h => Advert.y f) fun h => vo f / q6)) }) 2 (Tropic.Op.sub q4 q5 (Advert.y f)) 11 rfl rfl
                             have q8 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => vo f / q6 - Advert.y f) fun h => q5) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 q5 (Advert.y f))
                               (Tropic.fork q4 3 (fun h => Advert.y f) fun h => vo f / q6)) }) 3 (Advert.y f) 11 rfl rfl
                             have q9 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => vo f / q6 - Advert.y f) fun h => q5) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 q5 (Advert.y f))
                               (Tropic.fork q4 3 (fun h => Advert.y f) fun h => vo f / q6)) }) 1 q5 11 rfl rfl
                             have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (Tropic.Op.subRow q4 q5 (Advert.y f))
                             have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) _ _ q8 _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                             have q12 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
                             have q13 := @Iff.mp (1 ≤ Advert.y f) (Tropic.Good q4 true true (Tropic.Op.sub q4 q5 (Advert.y f))) (Tropic.Op.leSub q4 q5 (Advert.y f)) y
                             have q14 := Tropic.Lin.plus _ _ _ _ _ q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q7 q13)
                             have q17 := fun (q15 : ¬Tropic.Good q4 true false (Tropic.Op.inv q4 q6)) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast (Playhouse.high z).n) 0) (¬Tropic.Good q4 true true q6) (Tropic.Op.ltNot q4
                               (Tropic.Step.zero q4) q6) (@And.left _ _ (@Settings.on_n _)) (@Iff.mp _ _ (@Tropic.Step.inv_good q4 q6 _ rfl _ _) (@Tropic.Step.sign_cover q4 _ q15))
                             have q19 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => vo f / q6 - Advert.y f) fun h => q5) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 q5 (Advert.y f))
                               (Tropic.fork q4 3 (fun h => Advert.y f) fun h => vo f / q6)) }) 4 (vo f / q6) 11 rfl rfl
                             have q20 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => vo f / q6 - Advert.y f) fun h => q5) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 q5 (Advert.y f))
                               (Tropic.fork q4 3 (fun h => Advert.y f) fun h => vo f / q6)) }) 0 (vo f / q6 - Advert.y f) 11 rfl rfl
                             have q25 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (Playhouse.high z).r) (Scale.v (Playhouse.high z).h) q5) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
                             have q26 := Tropic.Step.cmp_link q4 (Q 400000000) (Scale.v (Playhouse.high z).h) q5 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q25)
                             have q28 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v Ceiling) q5 (vo f / q6 - Advert.y f)) (@Iff.refl _) (@And.right _ _ (@units z f qi1))
                             have q30 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => vo f / q6 - Advert.y f) fun h => q5) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 q5 (Advert.y f))
                               (Tropic.fork q4 3 (fun h => Advert.y f) fun h => vo f / q6)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                             have q32 := fun (q1 : ¬0 ≤ vo f) => have q18 := (Tropic.Step.prod_sign q4 (vo f) (Tropic.Op.inv q4 q6) (vo f / q6) (Tropic.Op.divRow q4 (vo f) q6) true false (Tropic.Step.sign_cover q4 (vo f) q1)
                               (Classical.byContradiction q17) :); have q23 := (fun (q2 : ¬Tropic.Promo q4 false q5 (vo f / q6 - Advert.y f)) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                               (Tropic.Lin.ofGood _ _ _ q5 true _ _ q19 q18) (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q20 q2) :); (Tropic.Lin.finish q4
                               ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => vo f / q6 - Advert.y f) fun h => q5) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 q5 (Advert.y f)) (Tropic.fork q4 3 (fun h => Advert.y f)
                               fun h => vo f / q6)) }) true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q4 _ 1 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q21) 0 (@Tropic.checked q4 _ _ 11 rfl rfl) (Tropic.Step.pos_one q4) :) :);
                               have q24 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q23) :); have q27 := (Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _ q24 q26 :); have q29 := (Tropic.Mag.weak _ _ _
                               (Tropic.Step.two q4) _ _ q9 _ _ q20 q24 q26 (Tropic.Mag.twoMark q4 (Scale.v Ceiling)) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ q9 q28 q27 _ q29 q30 :); (Tropic.Mag.finish _ _ q31 :)
                             exact Classical.byContradiction q32)
    (suffices q0 : ∀ (P : Production), (Score (Gate.Theater.P (Scenery.theater P.toScenery)) P.K0) → ∀ {x14 : Flyer P.toScenery}, (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (Stamp.m x14.s P.dial.n)) → (@LE.le ℝ _ 1 (Nat.cast
       (Scenery.N P.toScenery))) → (0 ≤ Flyer.v x14) → (@Eq (Scenery.Cols P.toScenery) x14.A (@OfNat.ofNat (Scenery.Cols P.toScenery) (nat_lit 0) (@Zero.toOfNat0 (Scenery.Cols P.toScenery) _))) → Flyer.Backed x14
       (Scenery.rods P.toScenery * (∑ j : Scenery.Pad P.toScenery, Flyer.u x14 j + (Flyer.v x14 - (Nat.cast (Stamp.m x14.s P.dial.n) * Band.ell x14.s.toBand + OfNat.ofNat (nat_lit 1) * Nat.cast (Stamp.m x14.s P.dial.n) * Real.exp (-Nat.cast
       (Scenery.N P.toScenery)))))) (Scenery.rods P.toScenery * (Nat.cast (Stamp.m x14.s P.dial.n) * (x14.s.a⁻¹ - x14.s.b⁻¹) * (Flyer.v x14 + Nat.cast (Stamp.m x14.s P.dial.n) * (OfNat.ofNat
       (nat_lit 0) + Scenery.coeff P.toScenery * Real.log (Nat.cast (nat_lit 2) / Band.ell x14.s.toBand)) + Scenery.coeff P.toScenery * Nat.cast (Scenery.N P.toScenery) ^ OfNat.ofNat (nat_lit 6) / Band.ell x14.s.toBand))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Production
        let q25 := Slot.m (s f) (Playhouse.n z)
        let q30 := fixed ℝ
        let q53 := Playhouse.tax z (s f) 1
        let q54 := vo f - q53
        let q55 := vsum f + q54
        have q56 := @instMulHy._proof_1 ℝ Real.instMul (Playhouse.rods z) q55
        let q61 : (Hy ℝ) := hnatCast q25
        let q62 := Slot.ell (s f)
        let q63 := q61 * q62
        let q64 := 1 * q61
        let q65 := -Playhouse.fader z
        let q66 := q64 * hexp q65
        have q80 := @instMulHy._proof_1 ℝ Real.instMul q64 (hexp q65)
        have q83 := @instNegHy._proof_1 ℝ Real.instNeg (Playhouse.fader z)
        let q97 := Playhouse.rods z * q55
        let q99 := Playhouse.due z (s f) (vo f) 0
        have q100 := @instMulHy._proof_1 ℝ Real.instMul (Playhouse.rods z) q99
        let q101 := q61 * Playhouse.amp (s f)
        let q102 := Playhouse.coeff z * Playhouse.trouble (s f)
        let q103 := 0 + q102
        let q104 := q61 * q103
        let q105 := vo f + q104
        let q106 := Playhouse.fader z ^ 6
        let q107 := Playhouse.coeff z * q106
        let q108 := q107 / q62
        let q109 := q105 + q108
        have q110 := @instMulHy._proof_1 ℝ Real.instMul q61 (Playhouse.amp (s f))
        have q111 := @instSubHy._proof_1 ℝ Real.instSub ((Slot.a (s f))⁻¹) ((Slot.b (s f))⁻¹)
        have q112 := @instInvHy._proof_1 ℝ Real.instInv (Slot.a (s f))
        have q116 := @instInvHy._proof_1 ℝ Real.instInv (Slot.b (s f))
        have q123 := @instMulHy._proof_1 ℝ Real.instMul (Playhouse.coeff z) (Playhouse.trouble (s f))
        have q126 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 2 q62
        have q138 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q107 q62
        have q139 := @instMulHy._proof_1 ℝ Real.instMul (Playhouse.coeff z) q106
        have q140 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 6 (Playhouse.fader z)
        let q150 := Playhouse.rods z * q99
        have q170 := fun (q1 : ShelfModel.Stage) => have q168 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q166 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
          have q164 := (fun (q7 : Reidx q5.stage) (q8 : ∀ (i : ShelfModel.Sample), Score (Gate.Theater.P (Scenery.theater (q2 (q5.run (q7.run i))).toScenery)) (q2 (q5.run (q7.run i))).K0) => have q9 := (Transfer.Prog.models_push _ (fun ρ =>
          Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Flyer ρ.2.toScenery) _ _ q9 :);
          have q162 := (fun (q11 : Reidx q7.stage) (q12 : (i : ShelfModel.Sample) → Flyer (q2 (q5.run (q7.run (q11.run i)))).toScenery) (q13 : Rep q11.stage f q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _
          (fun i => 0) (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage ℕ 0) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run (q11.run i))))
          (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ q12 q15 q13 :);
          have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@s._proof_1 z f) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (s f) _ (fun i => (q12 i).s) (@Transfer.Prog.models_empty q11.stage) q17 :);
          have q19 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q11) :);
          have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q5.run (q7.run (q11.run i)))).toScenery)
          (@Transfer.Prog.models_empty q11.stage) q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 (sceneOf z.p)) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Playhouse.n z) _
          (fun i => (q2 (q5.run (q7.run (q11.run i)))).dial.n) q18 q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 (s f) (Playhouse.n z)) _ q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q25 _ (fun i => Stamp.m (q12 i).s (q2 (q5.run (q7.run (q11.run i)))).dial.n) q14 q24 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q26 :); have q161 := (fun (q28 : Reidx q11.stage)
          (q29 : ∀ (i : ShelfModel.Sample), 0 < Stamp.m (q12 (q28.run i)).s (q2 (q5.run (q7.run (q11.run (q28.run i))))).dial.n) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ 1 _ (fun i => 1)
          (@Transfer.Prog.models_empty q28.stage) (@Transfer.tr_std q28.stage ℝ 1) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.fader._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _
          (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q11) q28)) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ (Playhouse.fader z) _ (fun i => Nat.cast
          (Scenery.N (q2 (q5.run (q7.run (q11.run (q28.run i))))).toScenery)) q31 q32 :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q33 :); have q160 := (fun (q35 : Reidx q28.stage)
          (q36 : ∀ (i : ShelfModel.Sample), @LE.le ℝ _ 1 (Nat.cast (Scenery.N (q2 (q5.run (q7.run (q11.run (q28.run (q35.run i)))))).toScenery))) => have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ 0 _ (fun i => 0)
          (@Transfer.Prog.models_empty q35.stage) (@Transfer.tr_std q35.stage ℝ 0) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run (q11.run (q28.run (q35.run i))))))
          (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q11) q28) q35) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery)
          (Playhouse.Adverts z) _ f _ (fun i => q12 (q28.run (q35.run i))) q38 (Rep.reidx (@Rep.reidx _ _ _ f q12 q13 q28) q35) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@vo._proof_1 z f) _ q39 :);
          have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ (vo f) _ (fun i => Flyer.v (q12 (q28.run (q35.run i)))) q37 q40 :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q41 :); have q159 := (fun
          (q43 : Reidx q35.stage) (q44 : ∀ (i : ShelfModel.Sample), 0 ≤ Flyer.v (q12 (q28.run (q35.run (q43.run i))))) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run (q11.run
          (q28.run (q35.run (q43.run i))))))) (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q11) q28) q35) q43) :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ (fun i => q12 (q28.run (q35.run (q43.run i)))) q45 (@Rep.reidx _ _ _ f _ (Rep.reidx (@Rep.reidx _ _ _ f q12 q13 q28) q35) q43) :);
          have q47 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2.A = 0) _ _ q46 :); have q158 := (fun (q48 : Reidx q43.stage) (q49 : ∀ (i : ShelfModel.Sample), (q12 (q28.run (q35.run (q43.run (q48.run i))))).A = 0) => have q50 := (Rep.reidx
          (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q11) q28) q35) q43) q48 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i =>
          q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))) (@Transfer.Prog.models_empty q48.stage) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _
          (fun i => q12 (q28.run (q35.run (q43.run (q48.run i))))) q51 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (Rep.reidx (@Rep.reidx _ _ _ f q12 q13 q28) q35) q43) q48) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _
          (Playhouse.rods._proof_1 z) _ q51 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ (Playhouse.rods z) _ (fun i => Scenery.rods (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).toScenery)
          (@Transfer.Prog.models_empty q48.stage) q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@vsum._proof_1 z f) _ q52 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ (vsum f) _ (fun i => ∑ j, Flyer.u (q12
          (q28.run (q35.run (q43.run (q48.run i))))) j) (@Transfer.Prog.models_empty q48.stage) q59 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 (sceneOf z.p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q48.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q48.stage) q50))) :);
          have q68 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (s f) _ (fun i => (q12 (q28.run (q35.run (q43.run (q48.run i))))).s) (@Transfer.Prog.models_empty q48.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
          (@s._proof_1 z f) _ q52) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Playhouse.n z) _ (fun i => (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).dial.n) q68 q67 :);
          have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 (s f) (Playhouse.n z)) _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _ (fun i => Stamp.m (q12 (q28.run (q35.run (q43.run
          (q48.run i))))).s (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).dial.n) (@Transfer.Prog.models_empty q48.stage) q70 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast q25) _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q61 _ (fun i => Nat.cast (Stamp.m (q12 (q28.run (q35.run (q43.run (q48.run i))))).s (q2 (q5.run (q7.run (q11.run
          (q28.run (q35.run (q43.run (q48.run i)))))))).dial.n)) (@Transfer.Prog.models_empty q48.stage) q72 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 (s f)) _ q68 :); have q75 := (Transfer.Prog.models_push _
          (fun ρ => Band) (fixed Band) _ (Slot.I (s f)) _ (fun i => (q12 (q28.run (q35.run (q43.run (q48.run i))))).s.toBand) (@Transfer.Prog.models_empty q48.stage) q74 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1
          (Slot.I (s f))) _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q62 _ (fun i => Band.ell (q12 (q28.run (q35.run (q43.run (q48.run i))))).s.toBand) q73 q76 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℝ Real.instMul q61 q62) _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q63 _ (fun i => Nat.cast (Stamp.m (q12 (q28.run (q35.run (q43.run (q48.run i))))).s (q2 (q5.run (q7.run (q11.run
          (q28.run (q35.run (q43.run (q48.run i)))))))).dial.n) * Band.ell (q12 (q28.run (q35.run (q43.run (q48.run i))))).s.toBand) (@Transfer.Prog.models_empty q48.stage) q78 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℝ Real.instMul 1 q61) _ (@Transfer.Prog.models_push _ _ _ q30 _ q61 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q30 _ _ _ _ (@Transfer.Prog.models_empty q48.stage) (@Transfer.tr_std _ ℝ _)) q72) :);
          have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q64 _ (fun i => 1 * Nat.cast (Stamp.m (q12 (q28.run (q35.run (q43.run (q48.run i))))).s (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run
          (q48.run i)))))))).dial.n)) (@Transfer.Prog.models_empty q48.stage) q81 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ q83 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q30 _ _ _ _ (@Transfer.Prog.models_empty q48.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ q30 (Playhouse.fader._proof_1 z) _ q51)) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q65 _ (fun i => -Nat.cast (Scenery.N (q2 (q5.run (q7.run (q11.run (q28.run (q35.run
          (q43.run (q48.run i)))))))).toScenery)) (@Transfer.Prog.models_empty q48.stage) q84 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q65) _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _
          (hexp q65) _ (fun i => Real.exp (-Nat.cast (Scenery.N (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).toScenery))) q82 q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q66 _ (fun i =>
          1 * Nat.cast (Stamp.m (q12 (q28.run (q35.run (q43.run (q48.run i))))).s (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).dial.n) * Real.exp (-Nat.cast (Scenery.N (q2 (q5.run (q7.run (q11.run (q28.run
          (q35.run (q43.run (q48.run i)))))))).toScenery))) q79 (Transfer.Prog.rep_read _ _ _ _ _ q80 _ q87) :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q63 q66) _ q88 :);
          have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@vo._proof_1 z f) _ q52 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ (vo f) _ (fun i => Flyer.v (q12 (q28.run (q35.run (q43.run (q48.run i))))))
          (@Transfer.Prog.models_empty q48.stage) q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q53 _ (fun i => Nat.cast (Stamp.m (q12 (q28.run (q35.run (q43.run (q48.run i))))).s (q2 (q5.run (q7.run (q11.run (q28.run
          (q35.run (q43.run (q48.run i)))))))).dial.n) * Band.ell (q12 (q28.run (q35.run (q43.run (q48.run i))))).s.toBand + 1 * Nat.cast (Stamp.m (q12 (q28.run (q35.run (q43.run (q48.run i))))).s (q2 (q5.run (q7.run (q11.run (q28.run
          (q35.run (q43.run (q48.run i)))))))).dial.n) * Real.exp (-Nat.cast (Scenery.N (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).toScenery))) q91 q89 :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instSubHy._proof_1 ℝ Real.instSub (vo f) q53) _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q54 _ (fun i => Flyer.v (q12 (q28.run (q35.run (q43.run (q48.run i))))) - (Nat.cast (Stamp.m (q12 (q28.run
          (q35.run (q43.run (q48.run i))))).s (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).dial.n) * Band.ell (q12 (q28.run (q35.run (q43.run (q48.run i))))).s.toBand + 1 * Nat.cast (Stamp.m (q12 (q28.run
          (q35.run (q43.run (q48.run i))))).s (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).dial.n) * Real.exp (-Nat.cast (Scenery.N (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run
          (q48.run i)))))))).toScenery)))) q60 q93 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (vsum f) q54) _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q55 _ (fun i =>
          ∑ j, Flyer.u (q12 (q28.run (q35.run (q43.run (q48.run i))))) j + (Flyer.v (q12 (q28.run (q35.run (q43.run (q48.run i))))) - (Nat.cast (Stamp.m (q12 (q28.run (q35.run (q43.run (q48.run i))))).s (q2 (q5.run (q7.run (q11.run (q28.run
          (q35.run (q43.run (q48.run i)))))))).dial.n) * Band.ell (q12 (q28.run (q35.run (q43.run (q48.run i))))).s.toBand + 1 * Nat.cast (Stamp.m (q12 (q28.run (q35.run (q43.run (q48.run i))))).s (q2 (q5.run (q7.run (q11.run (q28.run
          (q35.run (q43.run (q48.run i)))))))).dial.n) * Real.exp (-Nat.cast (Scenery.N (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).toScenery))))) q58 q95 :); have q98 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q30 _ q97 _ (fun i => Scenery.rods (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).toScenery * (∑ j, Flyer.u (q12 (q28.run (q35.run (q43.run (q48.run i))))) j + (Flyer.v (q12 (q28.run (q35.run
          (q43.run (q48.run i))))) - (Nat.cast (Stamp.m (q12 (q28.run (q35.run (q43.run (q48.run i))))).s (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).dial.n) * Band.ell (q12 (q28.run (q35.run (q43.run
          (q48.run i))))).s.toBand + 1 * Nat.cast (Stamp.m (q12 (q28.run (q35.run (q43.run (q48.run i))))).s (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).dial.n) * Real.exp (-Nat.cast (Scenery.N (q2 (q5.run
          (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).toScenery)))))) q52 (Transfer.Prog.rep_read _ _ _ _ _ q56 _ q96) :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I (s f))) _ q75 :);
          have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ (Slot.a (s f)) _ (fun i => (q12 (q28.run (q35.run (q43.run (q48.run i))))).s.a) (@Transfer.Prog.models_empty q48.stage) q113 :);
          have q115 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ ((Slot.a (s f))⁻¹) _ (fun i => (q12 (q28.run (q35.run (q43.run (q48.run i))))).s.a⁻¹) (@Transfer.Prog.models_empty q48.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q112 _ q114) :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I (s f))) _ q75 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ (Slot.b (s f)) _ (fun i =>
          (q12 (q28.run (q35.run (q43.run (q48.run i))))).s.b) (@Transfer.Prog.models_empty q48.stage) q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ ((Slot.b (s f))⁻¹) _ (fun i => (q12 (q28.run (q35.run (q43.run
          (q48.run i))))).s.b⁻¹) q115 (Transfer.Prog.rep_read _ _ _ _ _ q116 _ q118) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ (Playhouse.amp (s f)) _ (fun i => (q12 (q28.run (q35.run (q43.run
          (q48.run i))))).s.a⁻¹ - (q12 (q28.run (q35.run (q43.run (q48.run i))))).s.b⁻¹) q73 (Transfer.Prog.rep_read _ _ _ _ _ q111 _ q119) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q101 _ (fun i => Nat.cast (Stamp.m
          (q12 (q28.run (q35.run (q43.run (q48.run i))))).s (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).dial.n) * ((q12 (q28.run (q35.run (q43.run (q48.run i))))).s.a⁻¹ - (q12 (q28.run (q35.run (q43.run
          (q48.run i))))).s.b⁻¹)) (@Transfer.Prog.models_empty q48.stage) (Transfer.Prog.rep_read _ _ _ _ _ q110 _ q120) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ 0 _ (fun i => 0)
          (@Transfer.Prog.models_empty q48.stage) (@Transfer.tr_std q48.stage ℝ 0) :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.coeff._proof_1 z) _ q51 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _
          (Playhouse.coeff z) _ (fun i => Scenery.coeff (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).toScenery) (@Transfer.Prog.models_empty q48.stage) q124 :);
          have q127 := (Transfer.Prog.rep_read _ _ _ _ _ q126 _ (@Transfer.Prog.models_push _ _ _ q30 _ q62 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q30 _ _ _ _ (@Transfer.Prog.models_empty q48.stage)
          (@Transfer.tr_std _ ℝ _)) q76) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ (2 / q62) _ (fun i => Nat.cast 2 / Band.ell (q12 (q28.run (q35.run (q43.run (q48.run i))))).s.toBand)
          (@Transfer.Prog.models_empty q48.stage) q127 :); have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (2 / q62)) _ q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ (Playhouse.trouble (s f)) _
          (fun i => Real.log (Nat.cast 2 / Band.ell (q12 (q28.run (q35.run (q43.run (q48.run i))))).s.toBand)) q125 q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q102 _ (fun i => Scenery.coeff (q2 (q5.run (q7.run
          (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).toScenery * Real.log (Nat.cast 2 / Band.ell (q12 (q28.run (q35.run (q43.run (q48.run i))))).s.toBand)) q122 (Transfer.Prog.rep_read _ _ _ _ _ q123 _ q130) :);
          have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd 0 q102) _ q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q103 _ (fun i => 0 + Scenery.coeff (q2 (q5.run (q7.run (q11.run
          (q28.run (q35.run (q43.run (q48.run i)))))))).toScenery * Real.log (Nat.cast 2 / Band.ell (q12 (q28.run (q35.run (q43.run (q48.run i))))).s.toBand)) q73 q132 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℝ Real.instMul q61 q103) _ q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q104 _ (fun i => Nat.cast (Stamp.m (q12 (q28.run (q35.run (q43.run (q48.run i))))).s (q2 (q5.run (q7.run
          (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).dial.n) * (0 + Scenery.coeff (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).toScenery * Real.log (Nat.cast 2 / Band.ell (q12 (q28.run (q35.run
          (q43.run (q48.run i))))).s.toBand))) q91 q134 :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (vo f) q104) _ q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q105 _
          (fun i => Flyer.v (q12 (q28.run (q35.run (q43.run (q48.run i))))) + Nat.cast (Stamp.m (q12 (q28.run (q35.run (q43.run (q48.run i))))).s (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run
          (q48.run i)))))))).dial.n) * (0 + Scenery.coeff (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).toScenery * Real.log (Nat.cast 2 / Band.ell (q12 (q28.run (q35.run (q43.run (q48.run i))))).s.toBand)))
          (@Transfer.Prog.models_empty q48.stage) q136 :); have q141 := (Transfer.Prog.rep_read _ _ _ _ _ q140 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q30 _ _ _ _ (@Transfer.Prog.models_empty q48.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ q30 (Playhouse.fader._proof_1 z) _ q51)) :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q106 _ ((fun i => Nat.cast (Scenery.N (q2 (q5.run (q7.run (q11.run (q28.run (q35.run
          (q43.run (q48.run i)))))))).toScenery) ^ 6 : (ShelfModel.Sample → ℝ)) :) q125 q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q107 _ (fun i => Scenery.coeff (q2 (q5.run (q7.run (q11.run (q28.run (q35.run
          (q43.run (q48.run i)))))))).toScenery * Nat.cast (Scenery.N (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).toScenery) ^ 6 :) (@Transfer.Prog.models_empty q48.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q139 _ q142) :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q62 _ (fun i => Band.ell (q12 (q28.run (q35.run (q43.run (q48.run i))))).s.toBand) q143 q76 :);
          have q145 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q108 _ (fun i => Scenery.coeff (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).toScenery * Nat.cast (Scenery.N (q2 (q5.run (q7.run (q11.run
          (q28.run (q35.run (q43.run (q48.run i)))))))).toScenery) ^ 6 / Band.ell (q12 (q28.run (q35.run (q43.run (q48.run i))))).s.toBand :) q137 (Transfer.Prog.rep_read _ _ _ _ _ q138 _ q144) :);
          have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q105 q108) _ q145 :); have q147 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q109 _ (fun i => Flyer.v (q12 (q28.run (q35.run (q43.run
          (q48.run i))))) + Nat.cast (Stamp.m (q12 (q28.run (q35.run (q43.run (q48.run i))))).s (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).dial.n) * (0 + Scenery.coeff (q2 (q5.run (q7.run (q11.run (q28.run
          (q35.run (q43.run (q48.run i)))))))).toScenery * Real.log (Nat.cast 2 / Band.ell (q12 (q28.run (q35.run (q43.run (q48.run i))))).s.toBand)) + Scenery.coeff (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run
          (q48.run i)))))))).toScenery * Nat.cast (Scenery.N (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).toScenery) ^ 6 / Band.ell (q12 (q28.run (q35.run (q43.run (q48.run i))))).s.toBand :) q121 q146 :);
          have q148 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q101 q109) _ q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q99 _ (fun i => Nat.cast (Stamp.m (q12 (q28.run (q35.run
          (q43.run (q48.run i))))).s (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).dial.n) * ((q12 (q28.run (q35.run (q43.run (q48.run i))))).s.a⁻¹ - (q12 (q28.run (q35.run (q43.run
          (q48.run i))))).s.b⁻¹) * (Flyer.v (q12 (q28.run (q35.run (q43.run (q48.run i))))) + Nat.cast (Stamp.m (q12 (q28.run (q35.run (q43.run (q48.run i))))).s (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run
          (q48.run i)))))))).dial.n) * (0 + Scenery.coeff (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).toScenery * Real.log (Nat.cast 2 / Band.ell (q12 (q28.run (q35.run (q43.run
          (q48.run i))))).s.toBand)) + Scenery.coeff (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).toScenery * Nat.cast (Scenery.N (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run
          (q48.run i)))))))).toScenery) ^ 6 / Band.ell (q12 (q28.run (q35.run (q43.run (q48.run i))))).s.toBand) :) q58 q148 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q30 _ q150 _ (fun i => Scenery.rods (q2 (q5.run (q7.run
          (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).toScenery * (Nat.cast (Stamp.m (q12 (q28.run (q35.run (q43.run (q48.run i))))).s (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).dial.n) * ((q12
          (q28.run (q35.run (q43.run (q48.run i))))).s.a⁻¹ - (q12 (q28.run (q35.run (q43.run (q48.run i))))).s.b⁻¹) * (Flyer.v (q12 (q28.run (q35.run (q43.run (q48.run i))))) + Nat.cast (Stamp.m (q12 (q28.run (q35.run (q43.run
          (q48.run i))))).s (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).dial.n) * (0 + Scenery.coeff (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).toScenery * Real.log
          (Nat.cast 2 / Band.ell (q12 (q28.run (q35.run (q43.run (q48.run i))))).s.toBand)) + Scenery.coeff (q2 (q5.run (q7.run (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).toScenery * Nat.cast (Scenery.N (q2 (q5.run (q7.run
          (q11.run (q28.run (q35.run (q43.run (q48.run i)))))))).toScenery) ^ 6 / Band.ell (q12 (q28.run (q35.run (q43.run (q48.run i))))).s.toBand)) :) q98 (Transfer.Prog.rep_read _ _ _ _ _ q100 _ q149) :);
          have q152 := (Transfer.Prog.tr_readProp _ (fun ρ => Flyer.Backed ρ.1.1.2 ρ.1.2 ρ.2) _ _ q151 :); have q156 := (fun (q153 : ShelfModel.Sample) => have q154 := (q8 (q11.run (q28.run (q35.run (q43.run (q48.run q153))))) :);
          (q0 _ q154 (q29 (q35.run (q43.run (q48.run q153)))) (q36 (q43.run (q48.run q153))) (q44 (q48.run q153)) (q49 q153) :) :); (Transfer.doneBase q48.stage _ (Transfer.finish (Backed f q97 q150) _ q152 q156) :) :);
          (Transfer.dischargeProof _ _ _ a _ q47 q158 :) :); (Transfer.dischargeProof _ _ _ v _ q42 q159 :) :); (Transfer.dischargeProof _ _ _ n _ q34 q160 :) :); (Transfer.dischargeProof _ _ _ m _ q27 q161 :) :); (Transfer.discharge _ _
          (Playhouse.Adverts z) _ _ q10 q162 :) :); (Transfer.dischargeProof _ _ _ g _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q1 q4 _ z.p q2 q3 q5))) q164 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q166 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q168 :)
        exact Transfer.doneClose _ _ q170); clear f direct fit a y g m n v; intro P g f m n v a)
    have := g.laws
    exact f.direct_back g.packets m n a v
  refine stock fit b fit.normal.2.2.2 (by (set_option backward.isDefEq.respectTransparency false in
                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                           let q5 := Q 300000000
                                           let q6 := Tropic.Step.zero q4
                                           have q8 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q6 q5) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q5 true q2)
                                           let q9 := Tropic.Step.one q4
                                           have q10 := Tropic.Step.cmp_link q4 (Scale.v StageSize.R) q5 q9 (@And.right _ _ (@QS_cmp _)) q8
                                           have q11 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                           let q12 := Ej 0
                                           have q13 := @Iff.mp _ (¬Tropic.Cmp q4 q12 (Ej 50) q9) (@Iff.refl _) q11
                                           let q14 := Scale.v (EjS 50)
                                           let q15 := Tropic.Step.cost q4 q14
                                           let q16 := HB.ell (Slot.I (s f))
                                           let q17 := Tropic.Op.sub q4 q9 q16
                                           let q18 := Q 510000000
                                           have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           let q20 := Scale.v Ceiling
                                           let q21 := Tropic.Op.sub q4 2 q20
                                           let q22 := Tropic.Step.cost q4 (Scale.v StageSize.R)
                                           let q23 : (Tropic.Basis q4) := { base := 23, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q15) fun h => q9) (Tropic.fork q4 2 (fun h => q14)
                                                                              (Tropic.fork q4 3 (fun h => q17) fun h => Ej 50))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q18) fun h => Tropic.Op.sub q4 q12 (Ej 50)) (Tropic.fork q4 7
                                                                              (fun h => q12) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 q12 q18) fun h => 2)))) (Tropic.fork q4 14 (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q21)
                                             fun h => q20) (Tropic.fork q4 12 (fun h => Tropic.Op.sub q4 q20 q14) (Tropic.fork q4 13 (fun h => q16) fun h => q22))) (Tropic.fork q4 16 (Tropic.fork q4 15 (fun h => Scale.v StageSize.R)
                                             fun h => Tropic.Step.cost q4 q20) (Tropic.fork q4 17 (fun h => Advert.y f * Slot.nu (s f) + Playhouse.coeff z * Slot.self (s f)) (Tropic.fork q4 18 (fun h => Tropic.Step.cost q4 q12) fun h =>
                                             Tropic.Op.sub q4 2 (Scale.v StageSize.R))))) }
                                           have q24 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl)
                                           have q25 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q24)
                                           let q27 := Tropic.Step.two q4
                                           have q28 := Tropic.Mag.ofUnit _ _ q5 _ (Tropic.Mag.negUnit _ _ _ q24)
                                           have q31 := fun (q29 : Tropic.Good q4 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q29)
                                           have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q23 _ _ (@Tropic.spot_intro q4 q23 6 _ 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 4 (Ej 50) 23 rfl rfl) q12 _
                                             (@Tropic.spot_intro q4 q23 7 q12 23 rfl rfl) (@Tropic.Op.subRow q4 q12 _)) _ (@Tropic.Lin.rzNeg q4 q23 _ (@Tropic.Lin.radd q4 q23 _ _ (@Tropic.spot_intro q4 q23 8 _ 23 rfl rfl) q18 _
                                             (Tropic.spot_intro q4 q23 5 q18 23 rfl rfl) q12 _ (@Tropic.spot_intro q4 q23 7 q12 23 rfl rfl) (@Tropic.Op.subRow q4 q12 q18)))
                                           have q39 := Tropic.spot_intro q4 q23 6 (Tropic.Op.sub q4 q12 (Ej 50)) 23 rfl rfl
                                           have q40 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q12 (Ej 50))) (Tropic.Op.leSub q4 q12 (Ej 50)) (@And.left _ _ (@Ej_trigger _))
                                           have q41 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q12 q18)) (Tropic.Op.eqSub q4 q12 q18) (And.left (And.right (Ej_trigger 0)))
                                           have q42 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q4 q23 8 _ 23 rfl rfl) (Tropic.Step.of_zero _ _ false q41)
                                           have q43 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q39 q40) (Tropic.Pack.spot (Nat.pow 23 8)) q42
                                           have q45 := fun (q35 : ¬Tropic.Promo q4 true q18 (Ej 50)) => have q37 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q23 4 (Ej 50) 23 rfl rfl) q35 :);
                                             have q38 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q36) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q37 :);
                                             (Tropic.Lin.finish q4 q23 true q18 true (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q4 q23 5 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q43) 0
                                                (@Tropic.checked q4 q23 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q6 q18) (@And.left _ _ (@Q_large _))) :)
                                           have q46 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q45)
                                           have q47 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 510000000 rfl
                                           have q48 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q18 q9) (@Iff.refl _) (Q_gap q47)
                                           have q49 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q4 q23 5 q18 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 4 (Ej 50) 23 rfl rfl) q46 (Tropic.Step.cmp_z _ _ _ _ q48)
                                             (Tropic.Mag.twoMark q4 q5)
                                           have q50 := Tropic.checked q4 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 23 5)))))) 23 rfl rfl
                                           have q52 := fun (q26 : Tropic.Cmp q4 q27 q15 q9) => have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q23 0 q15 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) q26 q31
                                             (Tropic.Mag.twoMark q4 q5) :); have q33 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q23 0 q15 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q28 _ q32)
                                             (@Tropic.checked q4 q23 _ 23 rfl rfl) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q23 4 (Ej 50) 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) (@And.right _ _
                                             (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13) q33 :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) _ _
                                             (Tropic.spot_intro q4 q23 5 q18 23 rfl rfl) q48 q10 _ (Tropic.Mag.plus _ _ _ _ q34 _ q49) q50 :); (Tropic.Mag.finish _ _ q51 :)
                                           have q53 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q4 q23 0 q15 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 2 q14 23 rfl rfl) (Tropic.Step.cost_ub _ _ q52) q31 (Tropic.Mag.twoMark q4 q12)
                                           have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q23 _ (@Tropic.Lin.rscale q4 q23 _ _ (@Tropic.spot_intro q4 q23 9 _ 23 rfl rfl) q9 _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) 1 2
                                             (@Tropic.Op.castRow q4 2))) _ (@Tropic.Lin.rzNeg q4 q23 _ (@Tropic.Lin.radd q4 q23 q21 _ (@Tropic.spot_intro q4 q23 10 q21 23 rfl rfl) q20 _ (@Tropic.spot_intro q4 q23 11 q20 23 rfl rfl) _ _
                                             (@Tropic.spot_intro q4 q23 9 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ q20)))
                                           have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q23 _ (@Tropic.Lin.radd q4 q23 _ _ (@Tropic.spot_intro q4 q23 12 _ 23 rfl rfl) q14 _ (Tropic.spot_intro q4 q23 2 q14 23 rfl rfl) q20 _
                                             (@Tropic.spot_intro q4 q23 11 q20 23 rfl rfl) (@Tropic.Op.subRow q4 q20 q14))) _ (@Tropic.Lin.rzTimes q4 q23 _ (@Tropic.Lin.radd q4 q23 q17 _ (Tropic.spot_intro q4 q23 3 q17 23 rfl rfl) q16 _
                                             (@Tropic.spot_intro q4 q23 13 q16 23 rfl rfl) q9 _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) (@Tropic.Op.subRow q4 q9 q16)) 2)
                                           have q57 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q55 _ q56)
                                           have q59 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q23 16 _ 23 rfl rfl) (@Tropic.Mag.rightMark q4 _ q12 q20 (@Tropic.Mag.leftMark q4 _ _ q5 (@Tropic.Mag.rootMark q4 _)))
                                           have q61 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q23 9 2 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) _ _ (Tropic.Op.castRow q4 2)
                                           have q62 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q23 10 q21 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 11 q20 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 9 2 23 rfl rfl)
                                             (Tropic.Op.subRow q4 2 q20)
                                           have q63 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 q23 _ (@Tropic.Lin.radd q4 q23 q17 _ (Tropic.spot_intro q4 q23 3 q17 23 rfl rfl) q16 _ (Tropic.spot_intro q4 q23 13 q16 23 rfl rfl) q9 _
                                             (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) (@Tropic.Op.subRow q4 q9 q16))) 2
                                           have q64 := Tropic.Lin.rzPlus _ _ _ q61 _ (Tropic.Lin.rzPlus _ _ _ q62 _ q63)
                                           have q67 := @Iff.mp _ (Tropic.Good q4 true true q21) (Tropic.Op.leSub q4 2 q20) (Scale.two_le Ceiling)
                                           have q68 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q4 q23 10 q21 23 rfl rfl) q67
                                           have q71 := fun (q69 : ¬Tropic.Good q4 true false q17) => @Iff.mp (q16 < 1) _ (Tropic.Op.ltNot q4 q16 q9) (Slot.ell_lt (s f)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q9 q16)
                                             (@Tropic.Step.sign_cover q4 q17 q69))
                                           have q72 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q4 q23 3 q17 23 rfl rfl) (Classical.byContradiction q71)
                                           have q73 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) q72 2
                                           have q74 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q68 _ q73
                                           have q76 := fun (q60 : ¬Tropic.Promo q4 true q16 q20) => have q65 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q23 11 q20 23 rfl rfl) q60 :); have q66 := (Tropic.Lin.plus _ _ _ _ _
                                             (Tropic.Lin.ofZero _ _ true q16 _ q64) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q65 :);
                                             (Tropic.Lin.finish q4 q23 true q16 true (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.spot_intro q4 q23 13 q16 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 23 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 3)) 2))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q74) 1
                                                (@Tropic.checked q4 q23 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q6 q16) (@HB.ell_pos _)) :)
                                           have q77 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q76)
                                           have q80 := fun (q78 : Tropic.Good q4 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q4 true true q16) (Tropic.Op.ltNot q4 q6 q16) (HB.ell_pos (Slot.I (s f)))
                                             (Tropic.Step.of_zero q4 q16 true q78)
                                           have q81 := Tropic.spot_intro q4 q23 16 (Tropic.Step.cost q4 q20) 23 rfl rfl
                                           have q82 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q12 q20) q5)
                                           have q83 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q4 q23 11 q20 23 rfl rfl) _ _ q81 (Tropic.Step.cost_lb q4 q20) (Tropic.Step.cmp_link _ q27 _ _ q77 q80) q82
                                           have q85 := Tropic.Lin.rzPlus _ _ _ q61 _ (@Tropic.Lin.rzPlus q4 q23 _ q62 _ (@Tropic.Lin.radd q4 q23 _ _ (@Tropic.spot_intro q4 q23 12 _ 23 rfl rfl) q14 _
                                             (Tropic.spot_intro q4 q23 2 q14 23 rfl rfl) q20 _ (Tropic.spot_intro q4 q23 11 q20 23 rfl rfl) (@Tropic.Op.subRow q4 q20 q14)))
                                           have q86 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q23 10 q21 23 rfl rfl) q67
                                           have q87 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q85) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q86
                                           have q89 := Tropic.spot_intro q4 q23 12 (Tropic.Op.sub q4 q20 q14) 23 rfl rfl
                                           have q90 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q20 q14) rfl)
                                           have q93 := fun (q84 : ¬Tropic.Promo q4 true q9 q14) => have q88 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q23 2 q14 23 rfl rfl) q84 :); have q91 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q88 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q89 q90) :);
                                             (Tropic.Lin.finish q4 q23 true q9 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) (Tropic.Lin.plus _ _ _ _ _ q87 _ q91) 1 (@Tropic.checked q4 q23 _ 23 rfl rfl)
                                                (Tropic.Step.pos_one q4) :)
                                           have q94 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q93)
                                           have q99 := fun (q97 : ¬Tropic.Good q4 true false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q4 true true q16) (Tropic.Op.ltNot q4 q6 q16) (HB.ell_pos (Slot.I (s f))) (Tropic.Step.sign_cover _ _ q97)
                                           have q100 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q4 q23 13 q16 23 rfl rfl) (Classical.byContradiction q99)
                                           have q101 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 13)) q100 2
                                           have q102 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q4 q23 3 q17 23 rfl rfl) (Classical.byContradiction q71)
                                           have q103 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) q102 2
                                           have q119 := Tropic.spot_intro q4 q23 15 (Scale.v StageSize.R) 23 rfl rfl
                                           have q121 := Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q24)
                                           have q124 := fun (q122 : Tropic.Good q4 false false q22) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q122)
                                           have q132 := Tropic.Lin.rzPlus _ _ _ q61 _ (@Tropic.Lin.rzPlus q4 q23 _ (@Tropic.Lin.radd q4 q23 _ _ (@Tropic.spot_intro q4 q23 19 _ 23 rfl rfl) _ _ q119 _ _
                                             (Tropic.spot_intro q4 q23 9 2 23 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _ q63)
                                           have q134 := Tropic.spot_intro q4 q23 19 (Tropic.Op.sub q4 2 (Scale.v StageSize.R)) 23 rfl rfl
                                           have q135 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v StageSize.R))) (Tropic.Op.leSub q4 2 (Scale.v StageSize.R)) (Scale.two_le (QS 300000000))
                                           have q136 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q134 q135) _ q73
                                           have q138 := fun (q131 : ¬Tropic.Promo q4 true q16 (Scale.v StageSize.R)) => have q133 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q132) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 23 15))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q119 q131) :); (Tropic.Lin.finish q4 q23 true q16 true (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.spot_intro q4 q23 13 q16 23 rfl rfl)
                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                    (Nat.pow 23 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus
                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap
                                                                                                                    (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                    (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                    (Nat.pow 23 1))))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                    (Tropic.Pack.spot (Nat.pow 23 19))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 3)) 2)))
                                                                                                                    (Tropic.Lin.plus _ _ _ _ _ q133 _ q136) 1 (@Tropic.checked q4 q23 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 q6 q16)
                                             (HB.ell_pos (Slot.I (s f)))) :)
                                           have q139 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q138)
                                           have q140 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q12 q20) q5)
                                           have q141 := Tropic.Mag.weak _ _ _ _ _ _ q119 _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) (And.left (QS_cmp 300000000)) (Tropic.Step.cmp_link _ q27 _ _ q139 q80)
                                             (Tropic.Mag.rightMark _ _ _ _ q140)
                                           have q146 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q23 _ _ q24) _ (@Tropic.Mag.marked q4 q23 _ q12 _ (@Tropic.spot_intro q4 q23 18 _ 23 rfl rfl) (@Tropic.Mag.leftMark q4 _ q12 q20
                                             (@Tropic.Mag.leftMark q4 _ _ q5 q140)))
                                           have q148 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q4 q23 _ (@Tropic.Lin.radd q4 q23 _ _ (@Tropic.spot_intro q4 q23 8 _ 23 rfl rfl) q18 _
                                             (Tropic.spot_intro q4 q23 5 q18 23 rfl rfl) q12 _ (Tropic.spot_intro q4 q23 7 q12 23 rfl rfl) (@Tropic.Op.subRow q4 q12 q18)))
                                           have q152 := fun (q147 : ¬Tropic.Promo q4 true q18 q12) => have q149 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q23 7 q12 23 rfl rfl) q147 :); have q150 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q149 (Tropic.Pack.spot (Nat.pow 23 8)) q42 :);
                                             (Tropic.Lin.finish q4 q23 true q18 true (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q4 q23 5 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 23 7))) (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Lin.plus _ _ _ _ _ q148 _ q150) 0 (@Tropic.checked q4 q23 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q6 q18) (@And.left _ _
                                             (@Q_large _))) :)
                                           have q153 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q152)
                                           have q154 := Tropic.Step.cmp_link _ q27 _ _ q153 (Tropic.Step.cmp_z _ _ _ _ q48)
                                           have q155 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q4 q23 7 q12 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q23 18 _ 23 rfl rfl) (Tropic.Step.cost_lb q4 q12) q154 q82
                                           have q156 := Tropic.Mag.plus _ _ _ _ q155 _ (@Tropic.Mag.weak q4 q23 _ q27 q18 _ (Tropic.spot_intro q4 q23 5 q18 23 rfl rfl) q12 _ (Tropic.spot_intro q4 q23 7 q12 23 rfl rfl) q153
                                             (Tropic.Step.cmp_z _ _ _ _ q48) q82)
                                           have q157 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 5 q18 23 rfl rfl) q48 q10 _ (Tropic.Mag.plus _ _ _ _ q146 _ q156)
                                             (@Tropic.checked q4 q23 _ 23 rfl rfl)
                                           have q162 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q20 q14) rfl)
                                           have q175 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q93)
                                           have q180 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q4 q23 _ (@Tropic.Lin.radd q4 q23 q17 _ (Tropic.spot_intro q4 q23 3 q17 23 rfl rfl) q16 _
                                             (Tropic.spot_intro q4 q23 13 q16 23 rfl rfl) q9 _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) (@Tropic.Op.subRow q4 q9 q16)))
                                           have q182 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q4 q23 13 q16 23 rfl rfl) (Classical.byContradiction q99)
                                           have q186 := fun (q184 : Tropic.Good q4 true true q17) => @Iff.mp (q16 < 1) _ (Tropic.Op.ltNot q4 q16 q9) (Slot.ell_lt (s f)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q9 q16) q184)
                                           have q188 := fun (q179 : ¬Tropic.Cmp q4 q27 q17 q9) => have q181 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) q179 :); have q183 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q181 (Tropic.Pack.spot (Nat.pow 23 13)) q182 :);
                                             (Tropic.Lin.finish q4 q23 true q17 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q4 q23 3 q17 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 23 1))) (Tropic.Pack.spot (Nat.pow 23 13)))) (Tropic.Lin.plus _ _ _ _ _ q180 _ q183) 0 (@Tropic.checked q4 q23 _ 23 rfl rfl) q186 :)
                                           have q192 := fun (q189 : Tropic.Good q4 false false q17) => have q190 := (@Iff.mpr _ (Tropic.Good q4 true true q17) (Tropic.Op.leSub q4 q9 q16) (Tropic.Step.of_zero _ _ true q189) :);
                                             (@Iff.mp (q16 < 1) _ (Tropic.Op.ltNot q4 q16 q9) (Slot.ell_lt (s f)) q190 :)
                                           have q193 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q23 3 q17 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) (Classical.byContradiction q188) q192 (Tropic.Mag.twoMark q4 q12)
                                           have q197 := Tropic.checked q4 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) 23 rfl rfl
                                           have q199 := fun (q1 : ¬Scale.Mod Ceiling (cash f)) => have q129 := (fun (q120 : Tropic.Cmp q4 q27 q22 q9) => have q125 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (Tropic.spot_intro q4 q23 14 q22 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) q120 q124 (Tropic.Mag.twoMark q4 q20) :); have q126 := (Tropic.Mag.forceMark _ _ _ _ _
                                             (Tropic.spot_intro q4 q23 14 q22 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q121 _ q125) (@Tropic.checked q4 q23 _ 23 rfl rfl) :); have q127 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (@Tropic.spot_intro q4 q23 17 _ 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) (Fit.cash fit) (@Tropic.Step.cmp_z q4 q20 _ q9 q1) q126 :);
                                             have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q23 17 _ 23 rfl rfl) q1 q10 _ q127 (@Tropic.checked q4 q23 _ 23 rfl rfl) :);
                                             (Tropic.Mag.finish _ _ q128 :) :); have q130 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q4 q23 14 q22 23 rfl rfl) _ _ q119 (Tropic.Step.cost_ub _ _ q129) q124 q82 :);
                                             have q142 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q23 _ _ (Tropic.Mag.negUnit _ _ _ q24)) _ (Tropic.Mag.plus _ _ _ _ q130 _ q141) :); have q143 := (Tropic.Mag.forceMark _ _ _ _ _
                                             (Tropic.spot_intro q4 q23 14 q22 23 rfl rfl) _ q142 (@Tropic.checked q4 q23 _ 23 rfl rfl) :); have q144 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 q23 17 _ 23 rfl rfl) _ _
                                             (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) (Fit.cash fit) (@Tropic.Step.cmp_z q4 q20 _ q9 q1) q143 :); have q145 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) _ _
                                             (@Tropic.spot_intro q4 q23 17 _ 23 rfl rfl) q1 q10 _ q144 (@Tropic.checked q4 q23 _ 23 rfl rfl) :); have q159 := (fun (q58 : Tropic.Cmp q4 q27 q14 q21) => have q95 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (Tropic.spot_intro q4 q23 2 q14 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 10 q21 23 rfl rfl) q58 (Tropic.Step.cmp_link _ q27 _ _ q94 q10) q82 :); have q109 := (fun
                                             (q107 : Tropic.Good q4 true false q21) => Tropic.Step.cmp_link _ _ _ _ q58 (Tropic.Step.cmp_link _ q27 _ _ q94 q10) (Tropic.Step.sign_zero _ _ q107 q67) :); have q111 := (fun
                                             (q96 : ¬Tropic.Cmp q4 q27 q21 q20) => have q104 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q23 11 q20 23 rfl rfl) q96 :); have q105 := (Tropic.Lin.plus _ _ _ _ _
                                             (@Tropic.Lin.ofZero q4 q23 _ q21 _ q64) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q104 :); have q106 := (Tropic.Lin.plus _ _ _ _ _ q105 _ (Tropic.Lin.plus _ _ _ _ _ q101 _ q103) :);
                                             (Tropic.Lin.finish q4 q23 true q21 false (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q4 q23 10 q21 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 23 11)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 13)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 3)) 2))) q106 0
                                             (@Tropic.checked q4 q23 _ 23 rfl rfl) q109 :) :); have q112 := (Tropic.Step.cmp_link _ _ _ _ q58 (Tropic.Step.cmp_link _ q27 _ _ q94 q10) :); have q113 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (Tropic.spot_intro q4 q23 10 q21 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 11 q20 23 rfl rfl) (Classical.byContradiction q111) q112 q82 :); have q114 := (Tropic.Mag.plus _ _ _ _
                                             (@Tropic.Mag.weak q4 q23 _ q27 q15 _ (Tropic.spot_intro q4 q23 0 q15 23 rfl rfl) q14 _ (Tropic.spot_intro q4 q23 2 q14 23 rfl rfl) (Tropic.Step.cost_ub _ _ q52) q31 q82) _
                                             (Tropic.Mag.plus _ _ _ _ q95 _ q113) :); have q115 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q59 _ q83) _ q114 :); have q116 := (Tropic.Mag.forceMark _ _ _ _ _
                                             (Tropic.spot_intro q4 q23 0 q15 23 rfl rfl) _ q115 (@Tropic.checked q4 q23 _ 23 rfl rfl) :); have q117 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q23 4 (Ej 50) 23 rfl rfl) _ _
                                             (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13) q116 :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                             (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 4 (Ej 50) 23 rfl rfl) q13 q10 _ q117 (@Tropic.checked q4 q23 _ 23 rfl rfl) :); have q158 := (Tropic.Mag.joinOut _ _ _ _
                                             (Tropic.Mag.joinOut _ _ _ _ q118 q145) q157 :); (Tropic.Mag.finish _ _ q158 :) :); have q160 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q4 q23 10 q21 23 rfl rfl) q159 :);
                                             have q161 := (Tropic.Lin.plus _ _ _ _ _ q57 (Tropic.Pack.spot (Nat.pow 23 10)) q160 :); have q169 := (fun (q163 : Tropic.Cmp q4 q27 q14 q16) => have q164 := (Tropic.Mag.plus _ _ _ _
                                             (Tropic.Mag.plus _ _ _ _ q59 _ q83) _ (@Tropic.Mag.plus q4 q23 _ _ (@Tropic.Mag.weak q4 q23 _ q27 q15 _ (Tropic.spot_intro q4 q23 0 q15 23 rfl rfl) q14 _
                                             (Tropic.spot_intro q4 q23 2 q14 23 rfl rfl) (Tropic.Step.cost_ub _ _ q52) q31 q82) _ (@Tropic.Mag.plus q4 q23 _ _ (@Tropic.Mag.weak q4 q23 _ q27 q16 _
                                             (Tropic.spot_intro q4 q23 13 q16 23 rfl rfl) q20 _ (Tropic.spot_intro q4 q23 11 q20 23 rfl rfl) q77 q80 q82) _ (@Tropic.Mag.weak q4 q23 _ q27 q14 _
                                             (Tropic.spot_intro q4 q23 2 q14 23 rfl rfl) q16 _ (Tropic.spot_intro q4 q23 13 q16 23 rfl rfl) q163 (Tropic.Step.cmp_link _ q27 _ _ q94 q10) q82))) :);
                                             have q165 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q23 0 q15 23 rfl rfl) _ q164 (@Tropic.checked q4 q23 _ 23 rfl rfl) :); have q166 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (Tropic.spot_intro q4 q23 4 (Ej 50) 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13) q165 :);
                                             have q167 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 4 (Ej 50) 23 rfl rfl) q13 q10 _ q166
                                             (@Tropic.checked q4 q23 _ 23 rfl rfl) :); have q168 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q167 q145) q157 :); (Tropic.Mag.finish _ _ q168 :) :);
                                             have q170 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q23 13 q16 23 rfl rfl) q169 :); have q171 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 23 13))) q170 2 :); have q177 := (fun (q54 : ¬Tropic.Cmp q4 q27 q14 q17) => have q172 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q23 3 q17 23 rfl rfl) q54 :);
                                             have q173 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q172 2 :); have q174 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 12))
                                             (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q89 q162) _ (Tropic.Lin.plus _ _ _ _ _ q171 _ q173) :); (Tropic.Lin.finish q4 q23 true q14 true (Tropic.Pack.spot (Nat.pow 23 2))
                                             (Tropic.spot_intro q4 q23 2 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                             (Nat.pow 23 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10))
                                             (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) 2))) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 23 12)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) 2))))
                                             (Tropic.Lin.plus _ _ _ _ _ q161 _ q174) 0 (@Tropic.checked q4 q23 _ 23 rfl rfl) q175 :) :); have q178 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q23 2 q14 23 rfl rfl) _ _
                                             (Tropic.spot_intro q4 q23 3 q17 23 rfl rfl) (Classical.byContradiction q177) (Tropic.Step.cmp_link _ q27 _ _ q94 q10) (Tropic.Mag.twoMark q4 q12) :); have q194 := (Tropic.Mag.plus _ _ _ _
                                             (Tropic.Mag.plus _ _ _ _ q25 _ q53) _ (Tropic.Mag.plus _ _ _ _ q178 _ q193) :); have q195 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 23 rfl rfl) _ q194
                                             (@Tropic.checked q4 q23 _ 23 rfl rfl) :); have q196 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q23 4 (Ej 50) 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) (And.right
                                             (EjS_cmp 50)) (Tropic.Step.cmp_z _ _ _ _ q13) q195 :); have q198 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 4
                                             (Ej 50) 23 rfl rfl) q13 q10 _ q196 q197 :); (Tropic.Mag.finish _ _ q198 :)
                                           exact Classical.byContradiction q199)) ?_ ?_
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     have q1 := Playhouse.unit_par z (vsum f + (vo f - Playhouse.tax z (s f) 1))
     have q2 := @congrArg _ Prop _ _ (fun _a => AlmostLE (Scale.v Ceiling) (earn f) _a) q1
     let q3 : (Hy ℝ) := hnatCast (Playhouse.n z)
     have q4 := @add_div (Obj.El (fixed ℝ)) Field.toSemifield.toDivisionSemiring (vsum f) (vo f - Playhouse.tax z (s f) 1) q3
     have q5 := @congrArg _ Prop _ _ (fun _a => AlmostLE (Scale.v Ceiling) (earn f) _a) q4
     have q6 := @sub_div (Obj.El (fixed ℝ)) instDivisionRingHy (vo f) (Playhouse.tax z (s f) 1) q3
     have q7 := @congrArg _ Prop _ _ (fun _a => AlmostLE (Scale.v Ceiling) (earn f) (vsum f / q3 + _a)) q6
     let q9 := vsum f / q3 + (vo f / q3 - Playhouse.tax z (s f) 1 / q3)
     have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q12 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q11 }
     let q13 := Tropic.Step.two q12
     let q14 := earn f - q9
     let q15 := max q14 0
     let q16 := Tropic.Step.one q12
     let q17 := Tropic.Op.sub q12 q15 q14
     let q18 := Playhouse.tax z (s f) 1 / q3 - Slot.mu (s f)
     let q19 : (Tropic.Basis q12) := { base := 33, env := Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => vsum f / q3 - total f) fun h => q16) (Tropic.fork q12 2 (fun h => q15) fun h => total f))
                                         (Tropic.fork q12 5 (Tropic.fork q12 4 (fun h => Advert.y f) fun h => total f + Advert.y f) (Tropic.fork q12 6 (fun h => total f + Advert.y f - Slot.mu (s f)) (Tropic.fork q12 7 (fun h => Slot.t
                                         (s f) * Slot.ell (s f)) fun h => vo f / q3 - Playhouse.tax z (s f) 1 / q3)))) (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => Playhouse.tax z (s f) 1 / q3) fun h => vo f / q3)
       (Tropic.fork q12 11 (fun h => vsum f / q3) (Tropic.fork q12 12 (fun h => q9) fun h => q14))) (Tropic.fork q12 15 (Tropic.fork q12 14 (fun h => q17) fun h => vo f / q3 - Advert.y f) (Tropic.fork q12 16 (fun h => q18)
       (Tropic.fork q12 17 (fun h => Tropic.Op.sub q12 q15 (Tropic.Step.zero q12)) fun h => Tropic.Step.zero q12)))) }
     have q20 := Tropic.spot_intro q12 q19 4 (Advert.y f) 33 rfl rfl
     have q21 := Tropic.spot_intro q12 q19 5 (total f + Advert.y f) 33 rfl rfl
     have q22 := @Eq.refl (Obj.El (fixed ℝ)) (total f + Advert.y f)
     have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q19 3 (total f) 33 rfl rfl) _ _ q20 _ _ q21 q22
     have q24 := Tropic.spot_intro q12 q19 7 (Slot.t (s f) * Slot.ell (s f)) 33 rfl rfl
     have q25 := Tropic.Op.subRow q12 (total f + Advert.y f) (Slot.t (s f) * Slot.ell (s f))
     have q26 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q12 q19 6 _ 33 rfl rfl) _ _ q24 _ _ q21 q25
     have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q23) _ q26
     have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q19 _ (@Tropic.Lin.radd q12 q19 _ _ (@Tropic.spot_intro q12 q19 8 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q12 q19 9 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q12 q19 10 _ 33 rfl rfl)
       (@Tropic.Op.subRow q12 _ _))) _ (@Tropic.Lin.radd q12 q19 _ _ (@Tropic.spot_intro q12 q19 11 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q12 q19 8 _ 33 rfl rfl) q9 _ (@Tropic.spot_intro q12 q19 12 q9 33 rfl rfl) rfl)
     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q19 q14 _ (@Tropic.spot_intro q12 q19 13 q14 33 rfl rfl) q9 _ (@Tropic.spot_intro q12 q19 12 q9 33 rfl rfl) _ _ (@Tropic.spot_intro q12 q19 6 _ 33 rfl rfl)
       (@Tropic.Op.subRow q12 _ q9)) _ (@Tropic.Lin.rzNeg q12 q19 _ (@Tropic.Lin.radd q12 q19 q17 _ (@Tropic.spot_intro q12 q19 14 q17 33 rfl rfl) q14 _ (@Tropic.spot_intro q12 q19 13 q14 33 rfl rfl) q15 _
       (@Tropic.spot_intro q12 q19 2 q15 33 rfl rfl) (@Tropic.Op.subRow q12 q15 q14)))
     have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q19 _ _ (@Tropic.spot_intro q12 q19 15 _ 33 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro q12 q19 10 _ 33 rfl rfl) (@Tropic.Op.subRow q12 _ _)) _ (@Tropic.Lin.rzNeg q12 q19 _
       (@Tropic.Lin.radd q12 q19 q18 _ (@Tropic.spot_intro q12 q19 16 q18 33 rfl rfl) _ _ q24 _ _ (@Tropic.spot_intro q12 q19 9 _ 33 rfl rfl) (@Tropic.Op.subRow q12 _ _)))
     have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q19 _ _ (@Tropic.spot_intro q12 q19 0 _ 33 rfl rfl) _ _ (Tropic.spot_intro q12 q19 3 (total f) 33 rfl rfl) _ _ (@Tropic.spot_intro q12 q19 11 _ 33 rfl rfl)
       (@Tropic.Op.subRow q12 _ _)) _ q30
     have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q27 _ q28) _ (Tropic.Lin.rzPlus _ _ _ q29 _ q31)
     have q36 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v (Playhouse.high z).r) (Scale.v (Playhouse.high z).h) q16) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
     have q37 := Tropic.Step.cmp_link q12 (Q 400000000) (Scale.v (Playhouse.high z).h) q16 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q36)
     have q40 := Tropic.Lin.ofZero _ _ false q15 _ (@Tropic.Lin.rzNeg q12 q19 _ (@Tropic.Lin.radd q12 q19 _ _ (@Tropic.spot_intro q12 q19 17 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q12 q19 18 _ 33 rfl rfl) q15 _
       (Tropic.spot_intro q12 q19 2 q15 33 rfl rfl) (@Tropic.Op.subRow q12 q15 _)))
     have q41 := Tropic.spot_intro q12 q19 18 (Tropic.Step.zero q12) 33 rfl rfl
     have q42 := Tropic.Lin.ofGood _ _ false q15 false _ _ q41 rfl
     have q58 := Tropic.Op.subRow q12 (|1|) (NF.dg (Playhouse.k z))
     let q59 := Tropic.Op.sub q12 |1| q16
     let q60 := Tropic.Op.sub q12 |1| (NF.dg (Playhouse.k z))
     let q61 : (Tropic.Basis q12) := { base := 19, env := Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q59) fun h => q16) (Tropic.fork q12 2 (fun h => |1|) fun h => q60)) (Tropic.fork q12 5 (Tropic.fork q12 4 (fun h =>
       NF.dg (Playhouse.k z)) fun h => Tropic.Op.sub q12 q16 (NF.dg (Playhouse.k z))) (Tropic.fork q12 6 (fun h => Tropic.Op.neg q12 q16) (Tropic.fork q12 7 (fun h => Tropic.Step.zero q12) fun h =>
       Tropic.Op.sub q12 |1| (Tropic.Op.neg q12 q16)))) }
     have q62 := Tropic.spot_intro q12 q61 4 (NF.dg (Playhouse.k z)) 19 rfl rfl
     have q63 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q61 3 q60 19 rfl rfl) _ _ q62 _ _ (Tropic.spot_intro q12 q61 2 (|1|) 19 rfl rfl) q58
     have q64 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q12 q61 5 _ 19 rfl rfl) _ _ q62 _ _ (Tropic.spot_intro q12 q61 1 q16 19 rfl rfl) (Tropic.Op.subRow q12 q16 (NF.dg (Playhouse.k z)))
     have q65 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q63) _ q64
     have q66 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 _ _ _ (@Tropic.spot_intro q12 _ 0 _ 19 rfl rfl) q16 _ (@Tropic.spot_intro q12 _ 1 q16 19 rfl rfl) _ _ (@Tropic.spot_intro q12 _ 2 _ 19 rfl rfl)
       (@Tropic.Op.subRow q12 _ q16)) _ q65
     have q69 := Tropic.Op.leSub q12 (|1|) (NF.dg (Playhouse.k z))
     have q73 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q61 _ (@Tropic.Lin.radd q12 q61 _ _ (@Tropic.spot_intro q12 q61 6 _ 19 rfl rfl) q16 _ (Tropic.spot_intro q12 q61 1 q16 19 rfl rfl) _ _
       (@Tropic.spot_intro q12 q61 7 _ 19 rfl rfl) (@Tropic.Op.negRow q12 q16))) _ (@Tropic.Lin.radd q12 q61 _ _ (@Tropic.spot_intro q12 q61 8 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q12 q61 6 _ 19 rfl rfl) _ _ (Tropic.spot_intro q12 q61 2
       (|1|) 19 rfl rfl) (@Tropic.Op.subRow q12 _ _))
     have q74 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q73 _ q65)
     have q75 := Tropic.spot_intro q12 q61 7 (Tropic.Step.zero q12) 19 rfl rfl
     have q76 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q12)
     have q77 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ q75 (Tropic.Step.of_zero _ _ true q76)
     have q78 := Tropic.Lin.plus _ _ _ _ _ q74 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q77
     have q83 := Tropic.spot_intro q12 q61 5 (Tropic.Op.sub q12 q16 (NF.dg (Playhouse.k z))) 19 rfl rfl
     have q84 := @Iff.mp (1 ≤ NF.dg (Playhouse.k z)) (Tropic.Good q12 true true (Tropic.Op.sub q12 q16 (NF.dg (Playhouse.k z)))) (Tropic.Op.leSub q12 q16 (NF.dg (Playhouse.k z))) (NF.dg_ge (Playhouse.k z))
     have q86 := Tropic.spot_intro q12 q61 8 (Tropic.Op.sub q12 |1| (Tropic.Op.neg q12 q16)) 19 rfl rfl
     have q99 := fun (q57 : ¬|1| ≤ NF.dg (Playhouse.k z)) => have q71 := (fun (q68 : Tropic.Good q12 false false q60) => have q70 := (@Iff.mpr _ (Tropic.Good q12 true true q60) q69 (Tropic.Step.of_zero _ _ true q68) :); (q57 q70 :) :);
       have q81 := (fun (q79 : ¬Tropic.Good q12 true false q60) => q57 (@Iff.mpr _ _ q69 (@Tropic.Step.sign_cover q12 q60 q79)) :); have q82 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q12 q61 3 q60 19 rfl rfl)
       (Classical.byContradiction q81) :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 3)) q82 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q83 q84) :); have q90 := (fun
       (q72 : ¬Tropic.Good q12 false false q59) => have q87 := (Tropic.Step.of_zero _ (Tropic.Op.sub q12 |1| (Tropic.Op.neg q12 q16)) true (@Tropic.Op.maxComp q12 q16 _ q72) :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q86 q87) _ q85 :); (Tropic.Lin.finish q12 q61 true q16 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q12 q61 1 q16 19 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 4)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q88) 1 (@Tropic.checked q12 q61 _ 19 rfl rfl) (Tropic.Step.pos_one q12) :) :); have q92 := (fun (q67 : Tropic.Cmp q12 q13 q60 q59) =>
       Tropic.Step.cmp_link _ _ _ _ q67 q71 (Classical.byContradiction q90) :); have q93 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q61 0 q59 19 rfl rfl) q92 :); have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 19 0))) q93 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (@Tropic.Lin.ofGood q12 q61 _ q60 _ _ _ q83 q84) :); have q95 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q60 _ q66) _ q94 :);
       have q97 := (fun (q96 : Tropic.Good q12 true true q60) => q57 (@Iff.mpr _ _ q69 q96) :);
       (Tropic.Lin.finish q12 q61 true q60 true (Tropic.Pack.spot (Nat.pow 19 3)) (@Tropic.spot_intro q12 _ 3 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
          (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))))
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) q95 0 (@Tropic.checked q12 q61 _ 19 rfl rfl) q97 :)
     have q100 := @Playhouse.tax_value _ _ qi1 (@And.left _ _ (@Fit.normal z f fit)) _ (Classical.byContradiction q99)
     have q101 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v Ceiling) q16 q18) (@Iff.refl _) q100
     have q111 := Tropic.spot_intro q12 q19 0 (vsum f / q3 - total f) 33 rfl rfl
     have q112 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v Ceiling) q16 (vsum f / q3 - total f)) (@Iff.refl _) (@And.left _ _ (@units z f qi1))
     have q115 := Tropic.checked q12 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))))) 33 rfl rfl
     have q117 := fun (q8 : ¬AlmostLE (Scale.v Ceiling) (earn f) q9) => have q35 := (fun (q34 : ¬Tropic.Cmp q12 (Scale.v Ceiling) q16 q15) => q8 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q38 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q35) q37 :); have q47 := (fun (q39 : ¬Tropic.Good q12 false false q17) => have q43 := (Tropic.Op.maxComp q12 q14 (Tropic.Step.zero q12) q39 :); have q44 := (Tropic.Lin.ofGood _ _ false q15 false _ _
       (@Tropic.spot_intro q12 q19 17 _ 33 rfl rfl) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 18)) q42 (Tropic.Pack.spot (Nat.pow 33 17)) q44 :); (Tropic.Lin.finish q12 q19 false q15 false (Tropic.Pack.spot
       (Nat.pow 33 2)) (Tropic.spot_intro q12 q19 2 q15 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 17)) (Tropic.Pack.spot (Nat.pow 33 18))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 18)) (Tropic.Pack.spot (Nat.pow 33 17)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q45) 0 (@Tropic.checked q12 q19 _ 33 rfl rfl) q38 :) :); have q49 := (fun
       (q33 : Tropic.Cmp q12 q13 q15 q17) => Tropic.Step.cmp_link _ _ _ _ q33 q38 (Classical.byContradiction q47) :); have q50 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q19 14 q17 33 rfl rfl) q49 :);
       have q51 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q15 _ q32) (Tropic.Pack.spot (Nat.pow 33 14)) q50 :); have q54 := (fun (q52 : Tropic.Cmp q12 q13 q15 (vo f / q3 - Advert.y f)) =>
       have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 q19 15 _ 33 rfl rfl) _ _ (Tropic.spot_intro q12 q19 1 q16 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@units z f qi1)))
       (@Tropic.Step.cmp_link q12 q13 q15 _ q52 q38) _ (@Tropic.Mag.plus q12 q19 _ _ (@Tropic.Mag.weak q12 q19 _ _ q16 _ (Tropic.spot_intro q12 q19 1 q16 33 rfl rfl) q15 _ (Tropic.spot_intro q12 q19 2 q15 33 rfl rfl)
       (Classical.byContradiction q35) q37 (@Tropic.Mag.rootMark q12 _)) _ (@Tropic.Mag.weak q12 q19 _ q13 q15 _ (Tropic.spot_intro q12 q19 2 q15 33 rfl rfl) _ _ (@Tropic.spot_intro q12 q19 15 _ 33 rfl rfl) q52 q38
       (@Tropic.Mag.twoMark q12 _))) (@Tropic.checked q12 q19 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q53 :) :); have q55 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (@Tropic.spot_intro q12 q19 15 _ 33 rfl rfl) q54 :); have q103 := (fun
       (q56 : Tropic.Cmp q12 q13 q15 q18) => have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q19 16 q18 33 rfl rfl) _ _ (Tropic.spot_intro q12 q19 1 q16 33 rfl rfl) q101 (Tropic.Step.cmp_link _ _ _ _ q56 q38) _
       (@Tropic.Mag.plus q12 q19 _ _ (@Tropic.Mag.weak q12 q19 _ _ q16 _ (Tropic.spot_intro q12 q19 1 q16 33 rfl rfl) q15 _ (Tropic.spot_intro q12 q19 2 q15 33 rfl rfl) (Classical.byContradiction q35) q37 (@Tropic.Mag.rootMark q12 _)) _
       (@Tropic.Mag.weak q12 q19 _ q13 q15 _ (Tropic.spot_intro q12 q19 2 q15 33 rfl rfl) q18 _ (Tropic.spot_intro q12 q19 16 q18 33 rfl rfl) q56 q38 (@Tropic.Mag.twoMark q12 _))) (@Tropic.checked q12 q19 _ 33 rfl rfl) :);
       (Tropic.Mag.finish _ _ q102 :) :); have q104 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q19 16 q18 33 rfl rfl) q103 :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 33 15))) q55 (Tropic.Pack.spot (Nat.pow 33 16)) q104 :); have q109 := (fun (q10 : ¬Tropic.Cmp q12 q13 q15 (vsum f / q3 - total f)) => have q106 := (Tropic.Lin.ofSmall _ _ false _ true _ _
       (@Tropic.spot_intro q12 q19 0 _ 33 rfl rfl) q10 :); have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) q106 _ q105 :); (Tropic.Lin.finish q12 q19 false q15 false (Tropic.Pack.spot
       (Nat.pow 33 2)) (@Tropic.spot_intro q12 _ 2 q15 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14))
       (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 33 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))))))))) (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15))) (Tropic.Pack.spot (Nat.pow 33 16))))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q107) 0
       (@Tropic.checked q12 q19 _ 33 rfl rfl) q38 :) :); have q110 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q109) q38 :); have q113 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q19 1 q16 33 rfl rfl) _ _
       (Tropic.spot_intro q12 q19 2 q15 33 rfl rfl) (Classical.byContradiction q35) q37 (Tropic.Mag.rootMark q12 (Scale.v Ceiling)) :); have q114 := (Tropic.Mag.plus _ _ _ _ q113 _ (@Tropic.Mag.weak q12 q19 _ q13 q15 _
       (Tropic.spot_intro q12 q19 2 q15 33 rfl rfl) _ _ q111 (Classical.byContradiction q109) q38 (@Tropic.Mag.twoMark q12 _)) :); have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _ q111 _ _
       (Tropic.spot_intro q12 q19 1 q16 33 rfl rfl) q112 q110 _ q114 q115 :); (Tropic.Mag.finish _ _ q116 :)
     have q118 := Eq.mpr (id q5) (Eq.mpr (id q7) (Classical.byContradiction q117))
     exact Eq.mpr (id q2) q118)
  · rw [z.unit_rent, cash]
    simpa only [mul_zero,add_zero] using
      (z.due_value f.s fit.normal.1 (d := 0) (by (set_option backward.isDefEq.respectTransparency false in
                                                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                  have q4 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                                  have q6 := fun (q1 : ¬Scale.Mod Ceiling 0) => Tropic.Step.cmp_z q3 (Scale.v Ceiling) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                                  exact Classical.byContradiction q6)) fit.normal.2.1 f.units.2).le

lemma Fit.adjust (fit : f.Fit) (y : f.s.mu ≤ f.y) :
    Ceiling.Tiny (HFinset.card z.primes *
      ((2*z.bar*z.n)*(f.boxOffice - f.entry)) / (z.n : ℝˢ)^2) := by
  have n := z.np
  have c : Ceiling.Mod (HFinset.card z.primes : ℝˢ) :=
    by
      have : Ceiling.Light z.primes := z.sound.light_raw .high
      exact Ceiling.light_mod _
  rw [show HFinset.card z.primes *
      ((2*z.bar*z.n)*(f.boxOffice - f.entry)) / (z.n : ℝˢ)^2 =
      HFinset.card z.primes * (2*z.bar*(f.boxOffice/z.n - f.entry/z.n)) by
        field_simp]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := 2 * Playhouse.bar z
   let q4 : (Hy ℝ) := hnatCast (Playhouse.n z)
   let q5 := boxOffice f / q4 - Advert.entry f / q4
   let q6 := q3 * q5
   let q7 := hnatCast (HFinset.card (Playhouse.primes z)) * q6
   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q10 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
   let q11 := Tropic.Step.two q10
   let q12 := Tropic.Step.one q10
   let q13 := Scale.v (Playhouse.high z).h
   let q14 : (Tropic.Basis q10) := { base := 21, env := Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => Advert.entry f / q4 - earn f) fun h => q12) (Tropic.fork q10 2 (fun h => q3) fun h => q5))
                                       (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => q6) fun h => hnatCast (HFinset.card (Playhouse.primes z))) (Tropic.fork q10 6 (fun h => q7) fun h => (Playhouse.high z).bar))) (Tropic.fork q10 11
     (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => q13) fun h => Tropic.Step.cost q10 q13) (Tropic.fork q10 10 (fun h => Scale.v Ceiling) fun h => Tropic.Step.cost q10 (Scale.v Ceiling))) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h =>
     Advert.entry f / q4) fun h => boxOffice f / q4) (Tropic.fork q10 14 (fun h => boxOffice f / q4 - earn f) fun h => Advert.total f + Advert.y f - Slot.mu (s f)))) }
   have q15 := Tropic.spot_intro q10 q14 14 (boxOffice f / q4 - earn f) 21 rfl rfl
   have q16 := Tropic.spot_intro q10 q14 15 (Advert.total f + Advert.y f - Slot.mu (s f)) 21 rfl rfl
   have q17 := Tropic.spot_intro q10 q14 13 (boxOffice f / q4) 21 rfl rfl
   have q18 := Tropic.Op.subRow q10 (boxOffice f / q4) (Advert.total f + Advert.y f - Slot.mu (s f))
   have q19 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q10 q14 _ _ (@Tropic.spot_intro q10 q14 0 _ 21 rfl rfl) _ _ q16 _ _ (@Tropic.spot_intro q10 q14 12 _ 21 rfl rfl) (@Tropic.Op.subRow q10 _ _))
   have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 q18) _ q19
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 _ _ (@Tropic.Lin.radd q10 _ q5 _ (@Tropic.spot_intro q10 _ 3 q5 21 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 12 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 13 _ 21 rfl rfl)
     (@Tropic.Op.subRow q10 _ _))) _ q20
   have q26 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
   have q27 := @Iff.mp _ (¬Tropic.Cmp q10 (Q 300000000) (Q 400000000) q12) (@Iff.refl _) (Q_gap q26)
   have q28 := Tropic.Step.cmp_link q10 q13 (Q 400000000) q12 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q27)
   have q32 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q14 1 q12 21 rfl rfl)
   let q33 := Tropic.Mag.join q10 (Tropic.Mag.join q10 (Scale.v Ceiling) (Scale.v StageSize.R)) q13
   have q34 := Tropic.Mag.ofUnit _ _ q33 _ (Tropic.Mag.negUnit _ _ _ q32)
   have q41 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q10 q33 _ q13 (@Tropic.Mag.rootMark q10 q33))
   have q44 := Tropic.spot_intro q10 q14 5 (hnatCast (HFinset.card (Playhouse.primes z))) 21 rfl rfl
   have q50 := Tropic.spot_intro q10 q14 7 ((Playhouse.high z).bar) 21 rfl rfl
   have q51 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v (Playhouse.high z).u) (Playhouse.high z).bar q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))
   have q52 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q10 q33 _ q13 (@Tropic.Mag.rootMark q10 q33))
   have q53 := Tropic.Mag.weak _ _ _ _ _ _ q50 _ _ (Tropic.spot_intro q10 q14 1 q12 21 rfl rfl) (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ q51) q52
   have q55 := Tropic.Op.scaleMul q10 2 ((Playhouse.high z).bar) q3 1 2 rfl (Tropic.Op.castRow q10 2)
   have q56 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q10 q14 2 q3 21 rfl rfl) _ _ q50 _ _ q55
   have q57 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzNeg _ _ _ q56)
   have q70 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q14 9 _ 21 rfl rfl) (@Tropic.Mag.rightMark q10 q33 _ q13 (@Tropic.Mag.rootMark q10 q33))
   have q71 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v StageSize.R) q13 q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
   have q72 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q14 8 q13 21 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 9 _ 21 rfl rfl) (Tropic.Step.cost_lb q10 q13) (Tropic.Step.cmp_z _ _ _ _ q71) (Tropic.Mag.twoMark q10 q33)
   have q73 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q32) _ (Tropic.Mag.plus _ _ _ _ q70 _ q72)
   have q74 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q14 1 q12 21 rfl rfl) _ _ (Tropic.spot_intro q10 q14 8 q13 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))) q28 _ q73
     (@Tropic.checked q10 q14 _ 21 rfl rfl)
   have q75 := Tropic.spot_intro q10 q14 10 (Scale.v Ceiling) 21 rfl rfl
   have q76 := @Iff.mp _ (¬Tropic.Cmp q10 q13 (Scale.v Ceiling) q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.on_G _)))
   have q77 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q14 11 _ 21 rfl rfl) q41
   have q78 := Iff.refl (¬Grow 2 (Scale.v (Playhouse.high z).sharp) 1)
   have q79 := Settings.on_sharp ((Playhouse.high z).toSettings)
   have q80 := @Iff.mp _ (¬Tropic.Cmp q10 q11 (Scale.v Ceiling) q12) q78 (And.left q79)
   have q81 := Tropic.Mag.weak _ _ _ q11 _ _ q75 _ _ (@Tropic.spot_intro q10 q14 11 _ 21 rfl rfl) (Tropic.Step.cost_lb q10 (Scale.v Ceiling)) (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.twoMark q10 q33)
   have q82 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q32) _ (Tropic.Mag.plus _ _ _ _ q77 _ q81)
   have q83 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q14 1 q12 21 rfl rfl) _ _ q75 q76 q28 _ q82 (@Tropic.checked q10 q14 _ 21 rfl rfl)
   have q94 := Tropic.spot_intro q10 q14 0 (Advert.entry f / q4 - earn f) 21 rfl rfl
   have q95 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v Ceiling) q12 (Advert.entry f / q4 - earn f)) (@Iff.refl _) (@entry _ _ qi1 fit)
   have q96 := Tropic.checked q10 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))))) 21 rfl rfl
   have q99 := fun (q1 : ¬Scale.Tiny Ceiling q7) => have q25 := (fun (q24 : ¬Tropic.Cmp q10 (Scale.v Ceiling) q12 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q24) :); have q31 := (fun (q23 : Tropic.Good q10 false false q5) =>
     have q29 := (Tropic.Step.prod_right q10 (hnatCast (HFinset.card (Playhouse.primes z))) q6 q7 rfl (Tropic.Step.prod_right q10 q3 q5 q6 rfl q23) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) q28 q29 :) :);
     have q38 := (fun (q35 : Tropic.Good q10 false false q6) => have q36 := (Tropic.Step.prod_right q10 (hnatCast (HFinset.card (Playhouse.primes z))) q6 q7 rfl q35 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q25) q28 q36 :) :); have q39 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q14 2 q3 21 rfl rfl) _ _ (Tropic.spot_intro q10 q14 3 q5 21 rfl rfl) _ _
     (Tropic.spot_intro q10 q14 4 q6 21 rfl rfl) rfl q38 :); have q40 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q34 2) _ (Tropic.Mag.ofUnit _ _ q33 _ q39) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q14 1 q12 21 rfl rfl) _ _ (Tropic.spot_intro q10 q14 6 q7 21 rfl rfl) (Classical.byContradiction q25) q28 q41 :); have q43 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q14 q33 _
     (@Tropic.Mag.ofMul q10 q14 _ _ (@Tropic.spot_intro q10 q14 5 _ 21 rfl rfl) q6 _ (Tropic.spot_intro q10 q14 4 q6 21 rfl rfl) q7 _ (@Tropic.spot_intro q10 q14 6 q7 21 rfl rfl) rfl (@Tropic.Step.cmp_link q10 _ q12 q7
     (Classical.byContradiction q25) q28))) _ q42 :); have q48 := (fun (q45 : Tropic.Good q10 false false (hnatCast (HFinset.card (Playhouse.primes z)))) => have q46 := (Tropic.Step.prod_left q10 (hnatCast (HFinset.card
     (Playhouse.primes z))) q6 q7 rfl q45 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) q28 q46 :) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ (Tropic.spot_intro q10 q14 1 q12 21 rfl rfl) c q48 q41 :);
     have q62 := (fun (q59 : Tropic.Good q10 false false q3) => have q60 := (Tropic.Step.prod_right q10 (hnatCast (HFinset.card (Playhouse.primes z))) q6 q7 rfl (Tropic.Step.prod_left q10 q3 q5 q6 rfl q59) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q25) q28 q60 :) :); have q64 := (fun (q54 : ¬Tropic.Cmp q10 q11 q3 (Playhouse.high z).bar) => have q58 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))
     (Tropic.Lin.ofSmall _ _ false _ true _ _ q50 q54) 2 :); (Tropic.Lin.finish q10 q14 false q3 true (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q10 q14 2 q3 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 7)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) 2))
     (Tropic.Lin.plus _ _ _ _ _ q57 _ q58) 0 (@Tropic.checked q10 q14 _ 21 rfl rfl) q62 :) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q14 2 q3 21 rfl rfl) _ _ q50 (Classical.byContradiction q64) q62
     (Tropic.Mag.twoMark q10 q33) :); have q85 := (fun (q22 : Tropic.Cmp q10 q11 q5 (boxOffice f / q4 - earn f)) => have q66 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q14 q33 q11 q5 _
     (Tropic.spot_intro q10 q14 3 q5 21 rfl rfl) _ _ q15 q22 q31 (@Tropic.Mag.twoMark q10 q33)) _ q65 :); have q67 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q49 _ q53) _ q66 :); have q68 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q40 _ q43) _ q67 :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q10 q14 1 q12 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@house z f fit y)) (Tropic.Step.cmp_link _ _ _ _ q22 q31) _ q68
     (@Tropic.checked q10 q14 _ 21 rfl rfl) :); have q84 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q69 q74) q83 :); (Tropic.Mag.finish _ _ q84 :) :); have q90 := (fun (q8 : ¬Tropic.Cmp q10 q11 q5
     (Advert.entry f / q4 - earn f)) => have q86 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q10 q14 0 _ 21 rfl rfl) q8 :); have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14)))
     (Tropic.Lin.ofSmall _ _ false _ true _ _ q15 q85) (Tropic.Pack.spot (Nat.pow 21 0)) q86 :); have q88 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q5 _ q21) _ q87 :); (Tropic.Lin.finish q10 q14 false q5 true
     (Tropic.Pack.spot (Nat.pow 21 3)) (@Tropic.spot_intro q10 _ 3 q5 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot
     (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Pack.spot (Nat.pow 21 0)))) q88 0 (@Tropic.checked q10 q14 _ 21 rfl rfl) q31 :) :); have q91 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q90) q31 :);
     have q92 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q49 _ q53) _ (@Tropic.Mag.plus q10 q14 q33 _ (@Tropic.Mag.weak q10 q14 q33 q11 q5 _ (Tropic.spot_intro q10 q14 3 q5 21 rfl rfl) _ _
     (@Tropic.spot_intro q10 q14 0 _ 21 rfl rfl) (Classical.byContradiction q90) q31 (Tropic.Mag.twoMark q10 q33)) _ q65) :); have q93 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q40 _ q43) _ q92 :);
     have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _ q94 _ _ (Tropic.spot_intro q10 q14 1 q12 21 rfl rfl) q95 q91 _ q93 q96 :); have q98 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q97 q74) q83 :); (Tropic.Mag.finish _ _ q98 :)
   exact Classical.byContradiction q99)

theorem clearance [PrismAPI] (fit : f.Fit) (y : f.s.mu ≤ f.y)
    (dyad : z.high.Dyad f.s) (room : f.AllClear)
    {d} (cp : f.Discount d)
    (full : f.s.t*f.s.nu*(z.k.rd/2) ≤ₐ[Ceiling.v] d) :
    f.Stock f.earn f.cash := by
  have b : f.Backed (z.rods * f.entry)
      (z.rods * (f.due f.y + HFinset.card z.primes *
        ((2*z.bar*z.n)*(f.boxOffice - f.entry))) - d*z.rent) := by
    have g := z.score
    have m := z.order_pos f.s
    have n := z.wax.1
    have x (j) := (fit.range j).1
    have y := fit.span.1
    have h : 0 ≤ 2*z.bar*z.n := by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    let q3 := 2 * Playhouse.bar z
                                    let q4 : (Hy ℝ) := hnatCast (Playhouse.n z)
                                    let q5 := q3 * q4
                                    let q6 := (Playhouse.high z).bar
                                    have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                    have q9 := Tropic.Op.scaleMul q8 2 q6 q3 1 2 rfl (Tropic.Op.castRow q8 2)
                                    have q10 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 0 (fun h => q3) fun h => q6 }) 0 q3 7 rfl rfl
                                    have q11 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 0 (fun h => q3) fun h => q6 }) 1 q6 7 rfl rfl
                                    have q12 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rscale _ _ _ _ q10 _ _ q11 _ _ q9)
                                    let q15 := Tropic.Step.zero q8
                                    have q17 := fun (q14 : ¬Tropic.Good q8 true false q4) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast (Playhouse.high z).n) 0) (¬Tropic.Good q8 true true q4) (Tropic.Op.ltNot q8 q15 q4) (@And.left _ _
                                      (@Settings.on_n _)) (Tropic.Step.sign_cover _ _ q14)
                                    have q22 := And.right (Settings.gaps ((Playhouse.high z).toSettings))
                                    have q23 := @Iff.mp (0 < q6) (¬Tropic.Good q8 true true q6) (Tropic.Op.ltNot q8 q15 q6) (And.left (And.right q22))
                                    have q25 := fun (q1 : ¬0 ≤ q5) => have q19 := (fun (q13 : Tropic.Good q8 true false q3) => have q18 := (Tropic.Step.prod_sign q8 q3 q4 q5 rfl false false q13 (Classical.byContradiction q17) :);
                                      (q1 q18 :) :); have q20 := (Tropic.Lin.ofGood _ _ true q6 true _ _ q10 (Tropic.Step.sign_cover _ _ q19) :); have q21 := (Tropic.Lin.plus _ _ _ _ _ q12 (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 7 0))) q20 :); (Tropic.Lin.finish q8 ({ base := 7, env := Tropic.fork q8 0 (fun h => q3) fun h => q6 }) true q6 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl)
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 2)))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) q21 1 (@Tropic.checked q8 _ _ 7 rfl rfl) q23 :)
                                    exact Classical.byContradiction q25)
    (suffices q0 : ∀ (P : Production), (Score (Gate.Theater.P (Scenery.theater P.toScenery)) P.K0) → ∀ {x20 : Flyer P.toScenery}, (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (Stamp.m x20.s P.dial.n)) → (@LE.le ℝ _ 1 (Nat.cast
       (Scenery.N P.toScenery))) → Flyer.room x20 (OfNat.ofNat (nat_lit 1)) x20.y → (∀ (j : Scenery.Pad P.toScenery), OfNat.ofNat (nat_lit 0) ≤ x20.x j) → OfNat.ofNat (nat_lit 0) ≤ x20.y → OfNat.ofNat (nat_lit 0) ≤ Nat.cast
       (nat_lit 2) * P.bar * Nat.cast P.dial.n → ∀ {d : ℝ}, (∃ (save : Nat.Primes → ℝ), (∀ p ∈ P.primes, Flyer.cash x20 p (save p)) ∧ d = ∑ p ∈ P.primes, save p) → Flyer.Backed x20 (Scenery.rods P.toScenery * Flyer.entry x20)
       (Scenery.rods P.toScenery * (Flyer.due x20 x20.y + Nat.cast (Finset.card P.primes) * (Nat.cast (nat_lit 2) * P.bar * Nat.cast P.dial.n * (Flyer.boxOffice x20 - Flyer.entry x20))) - d * Scenery.rent P.toScenery) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Production
        let q14 := Playhouse.Adverts z
        let q20 := sceneOf z.p
        let q31 := fixed ℝ
        have q56 := @_root_.OAI.NumberTheory.EllipticRank.Casting.Advert.x._proof_1 z f
        have q67 := @_root_.OAI.NumberTheory.EllipticRank.Casting.Advert.y._proof_1 z f
        have q76 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q77 := 2 * Playhouse.bar z
        let q78 : (Hy ℝ) := hnatCast (Playhouse.n z)
        have q79 := @instMulHy._proof_1 ℝ Real.instMul 2 (Playhouse.bar z)
        have q85 := @hnatCast._proof_1 ℝ Real.instNatCast (Playhouse.n z)
        let q89 := q77 * q78
        let q105 := Playhouse.rods z
        let q106 := entry f
        let q113 : (Hy ℝ) := hnatCast (HFinset.card (Playhouse.primes z))
        let q114 := boxOffice f - q106
        let q115 := q89 * q114
        let q116 := q113 * q115
        let q117 := due f (Advert.y f) + q116
        let q118 := q105 * q117
        have q119 := @instSubHy._proof_1 ℝ Real.instSub q118 (d * Playhouse.rent z)
        have q120 := @instAddHy._proof_1 ℝ Real.instAdd (due f (Advert.y f)) q116
        have q123 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card (Playhouse.primes z))
        have q124 := @HFinset.card._proof_1 hPrimes (Playhouse.primes z)
        have q138 := @instSubHy._proof_1 ℝ Real.instSub (boxOffice f) q106
        have q150 := @instMulHy._proof_1 ℝ Real.instMul d (Playhouse.rent z)
        let q155 := q118 - d * Playhouse.rent z
        have q181 := fun (q1 : ShelfModel.Stage) => have q179 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q177 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
          have q175 := (fun (q7 : Reidx q5.stage) (q8 : ∀ (i : ShelfModel.Sample), Score (Gate.Theater.P (Scenery.theater (q2 (q5.run (q7.run i))).toScenery)) (q2 (q5.run (q7.run i))).K0) => have q9 := (Transfer.Prog.models_push _ (fun ρ =>
          Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Flyer ρ.2.toScenery) _ _ q9 :);
          have q174 := (fun (q11 : Reidx q7.stage) (q12 : (i : ShelfModel.Sample) → Flyer (q2 (q5.run (q7.run (q11.run i)))).toScenery) (q13 : Rep q11.stage f q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _
          (fun i => 0) (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage ℕ 0) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run (q11.run i))))
          (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q11) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) q14 _ f _ q12 q16 q13 :);
          have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@s._proof_1 z f) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (s f) _ (fun i => (q12 i).s) (@Transfer.Prog.models_empty q11.stage) q18 :);
          have q21 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q11) :);
          have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q20 _ (fun i => (q2 (q5.run (q7.run (q11.run i)))).toScenery)
          (@Transfer.Prog.models_empty q11.stage) q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q20) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Playhouse.n z) _ (fun i => (q2
          (q5.run (q7.run (q11.run i)))).dial.n) q19 q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 (s f) (Playhouse.n z)) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Slot.m (s f)
          (Playhouse.n z)) _ (fun i => Stamp.m (q12 i).s (q2 (q5.run (q7.run (q11.run i)))).dial.n) q15 q26 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q27 :); have q173 := (fun (q29 : Reidx q11.stage)
          (q30 : ∀ (i : ShelfModel.Sample), 0 < Stamp.m (q12 (q29.run i)).s (q2 (q5.run (q7.run (q11.run (q29.run i))))).dial.n) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ 1 _ (fun i => 1)
          (@Transfer.Prog.models_empty q29.stage) (@Transfer.tr_std q29.stage ℝ 1) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.fader._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _
          (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q11) q29)) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (Playhouse.fader z) _ (fun i => Nat.cast
          (Scenery.N (q2 (q5.run (q7.run (q11.run (q29.run i))))).toScenery)) q32 q33 :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q34 :); have q172 := (fun (q36 : Reidx q29.stage)
          (q37 : ∀ (i : ShelfModel.Sample), @LE.le ℝ _ 1 (Nat.cast (Scenery.N (q2 (q5.run (q7.run (q11.run (q29.run (q36.run i)))))).toScenery))) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2
          (q5.run (q7.run (q11.run (q29.run (q36.run i)))))) (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q11) q29) q36) :);
          have q39 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) q14 _ f _ (fun i => q12 (q29.run (q36.run i))) q38 (Rep.reidx (@Rep.reidx _ q14 _ f q12 q13 q29) q36) :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          Flyer.room ρ.2 1 ρ.2.y) _ _ q39 :); have q171 := (fun (q41 : Reidx q36.stage) (q42 : ∀ (i : ShelfModel.Sample), Flyer.room (q12 (q29.run (q36.run (q41.run i)))) 1 (q12 (q29.run (q36.run (q41.run i)))).y) =>
          have q43 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ ((Playhouse.showing z View.high).p) _ (fun i => q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run i))))))) (@Transfer.Prog.models_empty q41.stage)
          (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q11) q29) q36) q41) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Scenery.Pad ρ.2.toScenery) _ _ q43 :); have q62 := (fun (q45 : Obj.El (Playhouse.Pod z)) (q46 : Reidx q41.stage) (q47 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run
          (q46.run i)))))))).toScenery) (q48 : Rep q46.stage q45 q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q46.stage) (@Transfer.tr_std q46.stage ℝ 0) :);
          have q50 := (@ieval._proof_1 (Playhouse.Pod z) q31 (Advert.x f) q45 :); have q51 := (Rep.reidx (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q7) q11) q29) q36) q41) q46 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ ((Playhouse.showing z View.high).p) _ (fun i => q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run
          (q46.run i)))))))) (@Transfer.Prog.models_empty q46.stage) q51 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Pad ρ.2.toScenery) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (Playhouse.Pod z) _ (fun i => Scenery.Pad (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q46.run i)))))))).toScenery) (@Transfer.Prog.models_empty q46.stage) q53 :);
          have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q31 _ (fun i => ℝ) q54 (@Transfer.tr_std q46.stage Type ℝ) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ q56 _
          (@Transfer.Prog.models_push _ _ _ q14 _ f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q46.stage) q51) (@Rep.reidx _ q14 _ f _ (@Rep.reidx _ q14 _ f _ (Rep.reidx
          (@Rep.reidx _ q14 _ f q12 q13 q29) q36) q41) q46)) :); have q58 := (@Transfer.Prog.models_push q46.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Playhouse.Pod z) q31) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Playhouse.Pod z)) q31) (Advert.x f) (fun i =>
          ⟨⟨PUnit.unit, Scenery.Pad (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q46.run i)))))))).toScenery⟩, ℝ⟩) (fun i => (q12 (q29.run (q36.run (q41.run (q46.run i))))).x) q55 q57 :); have q59 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.2) (Playhouse.Pod z) _ q45 _ q47 q58 q48 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (ieval (Advert.x f) q45) _ (fun i => (q12 (q29.run (q36.run (q41.run (q46.run i))))).x (q47 i)) q49
          (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q59) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q60 :) :); have q63 := (@Transfer.tr_all q41.stage (Playhouse.Pod z) (fun i => Scenery.Pad (q2 (q5.run (q7.run (q11.run
          (q29.run (q36.run (q41.run i))))))).toScenery) (fun j => 0 ≤ ieval (Advert.x f) j) (fun i j => 0 ≤ (q12 (q29.run (q36.run (q41.run i)))).x j) q44 q62 :); have q170 := (fun (q64 : Reidx q41.stage) (q65 : ∀ (i : ShelfModel.Sample)
          (j : Scenery.Pad (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run i)))))))).toScenery), 0 ≤ (q12 (q29.run (q36.run (q41.run (q64.run i))))).x j) => have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ 0 _
          (fun i => 0) (@Transfer.Prog.models_empty q64.stage) (@Transfer.tr_std q64.stage ℝ 0) :); have q68 := (Rep.reidx (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q7) q11) q29) q36) q41) q64 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run i))))))))
          (@Transfer.Prog.models_empty q64.stage) q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) q14 _ f _ (fun i => q12 (q29.run (q36.run (q41.run (q64.run i))))) q69 (@Rep.reidx _ q14 _ f _
          (@Rep.reidx _ q14 _ f _ (Rep.reidx (@Rep.reidx _ q14 _ f q12 q13 q29) q36) q41) q64) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (Advert.y f) _ (fun i => (q12 (q29.run (q36.run (q41.run (q64.run i))))).y) q66
          (Transfer.Prog.rep_read _ _ _ _ _ q67 _ q70) :); have q72 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q71 :); have q169 := (fun (q73 : Reidx q64.stage) (q74 : ∀ (i : ShelfModel.Sample), 0 ≤ (q12 (q29.run (q36.run
          (q41.run (q64.run (q73.run i)))))).y) => have q75 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q73.stage) (@Transfer.tr_std q73.stage ℝ 0) :);
          have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q73.stage) (@Transfer.tr_std q73.stage ℝ (Nat.cast 2)) :); have q81 := (Transfer.Prog.models_push _ (fun ρ =>
          Scenery) (fixed Scenery) _ q20 _ (fun i => (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run i))))))))).toScenery) (@Transfer.Prog.models_empty q73.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
          (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q73.stage) (@Rep.reidx _ q4 _ z.p _ q68 q73))) :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _
          (snapshot._proof_6 q20) _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (Playhouse.bar z) _ (fun i => (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run i))))))))).bar) q80 q82 :);
          have q84 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q77 _ (fun i => Nat.cast 2 * (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run i))))))))).bar) (@Transfer.Prog.models_empty q73.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q79 _ q83) :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ q85 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q73.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_5 q20) _ q81)) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q78 _ (fun i => Nat.cast (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run
          (q73.run i))))))))).dial.n) q84 q86 :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q77 q78) _ q87 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q89 _ (fun i =>
          Nat.cast 2 * (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run i))))))))).bar * Nat.cast (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run i))))))))).dial.n) q75 q88 :);
          have q91 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q90 :); have q168 := (fun (q92 : Reidx q73.stage) (q93 : ∀ (i : ShelfModel.Sample), 0 ≤ Nat.cast 2 * (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run
          (q64.run (q73.run (q92.run i)))))))))).bar * Nat.cast (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run i)))))))))).dial.n) => have q96 := (Rep.reidx (@Rep.reidx _ q14 _ f _ (@Rep.reidx _ q14 _ f _
          (@Rep.reidx _ q14 _ f _ (Rep.reidx (@Rep.reidx _ q14 _ f q12 q13 q29) q36) q41) q64) q73) q92 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run (q11.run (q29.run (q36.run
          (q41.run (q64.run (q73.run (q92.run i)))))))))) (@Transfer.Prog.models_empty q92.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ q68 q73) q92) :); have q98 := (Transfer.Prog.models_push _ (fun ρ =>
          Flyer ρ.2.toScenery) q14 _ f _ (fun i => q12 (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run i))))))) q97 q96 :); have q166 := (fun (q94 : ShelfModel.Sample → ℝ) (q95 : Rep q92.stage d q94) =>
          have q99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ d _ q94 q98 q95 :); have q100 := (Transfer.Prog.tr_readProp _ (fun (ρ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × ℝ) =>
          ∃ (save : Nat.Primes → ℝ), (∀ p ∈ ρ.1.1.2.primes, Flyer.cash ρ.1.2 p (save p)) ∧ ρ.2 = ∑ p ∈ ρ.1.1.2.primes, save p) _ _ q99 :); have q165 := (fun (q101 : Reidx q92.stage)
          (q102 : ∀ (i : ShelfModel.Sample), ∃ (save : Nat.Primes → ℝ), (∀ p ∈ (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))))).primes, Flyer.cash (q12 (q29.run (q36.run (q41.run
          (q64.run (q73.run (q92.run (q101.run i)))))))) p (save p)) ∧ q94 (q101.run i) = ∑ p ∈ (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))))).primes, save p) =>
          have q103 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))))) (@Transfer.Prog.models_empty q101.stage)
          (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ q68 q73) q92) q101) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) q14 _ f _ (fun i => q12 (q29.run (q36.run (q41.run
          (q64.run (q73.run (q92.run (q101.run i)))))))) q103 (@Rep.reidx _ q14 _ f _ q96 q101) :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.rods._proof_1 z) _ q103 :); have q108 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q31 _ q105 _ (fun i => Scenery.rods (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))))).toScenery) (@Transfer.Prog.models_empty q101.stage) q107 :);
          have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (@entry._proof_1 z f) _ q104 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q106 _ (fun i => Flyer.entry (q12 (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run
          (q101.run i))))))))) q108 q109 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q105 q106) _ q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (q105 * q106) _ (fun i =>
          Scenery.rods (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))))).toScenery * Flyer.entry (q12 (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run
          (q101.run i))))))))) q104 q111 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (@due._proof_1 z f (Advert.y f)) _ (@Transfer.Prog.models_push _ _ _ q31 _ _ _ _ q104 (@Transfer.Prog.rep_read _ _ _ _ _ q31 q67 _ q104)) :);
          have q122 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (due f (Advert.y f)) _ (fun i => Flyer.due (q12 (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i)))))))) (q12 (q29.run (q36.run (q41.run (q64.run
          (q73.run (q92.run (q101.run i)))))))).y) (@Transfer.Prog.models_empty q101.stage) q121 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes)
          (@Transfer.Prog.models_empty q101.stage) (@Transfer.tr_std q101.stage Type Nat.Primes) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run
          (q64.run (q73.run (q92.run (q101.run i))))))))))) (@Transfer.Prog.models_empty q101.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ q68 q73) q92) q101) :);
          have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q20 _ (fun i => (q2 (q5.run (q7.run (q11.run (q29.run (q36.run
          (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))))).toScenery) (@Transfer.Prog.models_empty q101.stage) q127 :); have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_7 q20) _ q128 :);
          have q130 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset hPrimes) _ (Playhouse.primes z) _ (fun i => (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run
          (q101.run i))))))))))).primes) q125 q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card (Playhouse.primes z)) _ (fun i => Finset.card (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run
          (q64.run (q73.run (q92.run (q101.run i))))))))))).primes) (@Transfer.Prog.models_empty q101.stage) (Transfer.Prog.rep_read _ _ _ _ _ q124 _ q130) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q113 _ (fun i =>
          Nat.cast (Finset.card (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))))).primes)) (@Transfer.Prog.models_empty q101.stage) (Transfer.Prog.rep_read _ _ _ _ _ q123 _ q131) :);
          have q133 := (Transfer.Prog.rep_read _ _ _ _ _ q79 _ (@Transfer.Prog.models_push _ _ _ q31 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q31 _ _ _ _ (@Transfer.Prog.models_empty q101.stage) (@Transfer.tr_std _ ℝ _))
          (@Transfer.Prog.rep_read _ _ _ _ _ q31 (snapshot._proof_6 q20) _ q128)) :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q77 _ (fun i => Nat.cast 2 * (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run
          (q73.run (q92.run (q101.run i))))))))))).bar) (@Transfer.Prog.models_empty q101.stage) q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q78 _ (fun i => Nat.cast (q2 (q5.run (q7.run (q11.run (q29.run (q36.run
          (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))))).dial.n) q134 (@Transfer.Prog.rep_read _ _ _ _ _ q31 q85 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q101.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_5 q20) _ q128))) :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q77 q78) _ q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q31 _ q89 _ (fun i => Nat.cast 2 * (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))))).bar * Nat.cast (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run
          (q73.run (q92.run (q101.run i))))))))))).dial.n) (@Transfer.Prog.models_empty q101.stage) q136 :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _ (@boxOffice._proof_1 z f) _ q104 :); have q140 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q31 _ (boxOffice f) _ (fun i => Flyer.boxOffice (q12 (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))) (@Transfer.Prog.models_empty q101.stage) q139 :);
          have q141 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q106 _ (fun i => Flyer.entry (q12 (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))) q140 q109 :); have q142 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q31 _ q114 _ (fun i => Flyer.boxOffice (q12 (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i)))))))) - Flyer.entry (q12 (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))) q137
          (Transfer.Prog.rep_read _ _ _ _ _ q138 _ q141) :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q89 q114) _ q142 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q115 _
          (fun i => Nat.cast 2 * (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))))).bar * Nat.cast (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run
          (q101.run i))))))))))).dial.n * (Flyer.boxOffice (q12 (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i)))))))) - Flyer.entry (q12 (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run
          (q101.run i)))))))))) q132 q143 :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q113 q115) _ q144 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q116 _ (fun i => Nat.cast
          (Finset.card (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))))).primes) * (Nat.cast 2 * (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run
          (q101.run i))))))))))).bar * Nat.cast (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))))).dial.n * (Flyer.boxOffice (q12 (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run
          (q101.run i)))))))) - Flyer.entry (q12 (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))))) q122 q145 :); have q147 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q117 _ (fun i => Flyer.due (q12
          (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i)))))))) (q12 (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i)))))))).y + Nat.cast (Finset.card (q2 (q5.run (q7.run (q11.run (q29.run (q36.run
          (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))))).primes) * (Nat.cast 2 * (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))))).bar * Nat.cast (q2 (q5.run (q7.run
          (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))))).dial.n * (Flyer.boxOffice (q12 (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i)))))))) - Flyer.entry (q12 (q29.run (q36.run
          (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))))) q108 (Transfer.Prog.rep_read _ _ _ _ _ q120 _ q146) :); have q148 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q105 q117) _ q147 :);
          have q149 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q118 _ (fun i => Scenery.rods (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))))).toScenery * (Flyer.due (q12
          (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i)))))))) (q12 (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i)))))))).y + Nat.cast (Finset.card (q2 (q5.run (q7.run (q11.run (q29.run (q36.run
          (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))))).primes) * (Nat.cast 2 * (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))))).bar * Nat.cast (q2 (q5.run (q7.run
          (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))))).dial.n * (Flyer.boxOffice (q12 (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i)))))))) - Flyer.entry (q12 (q29.run (q36.run
          (q41.run (q64.run (q73.run (q92.run (q101.run i)))))))))))) (@Transfer.Prog.models_empty q101.stage) q148 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ d _ (fun i => q94 (q101.run i))
          (@Transfer.Prog.models_empty q101.stage) (Rep.reidx q95 q101) :); have q152 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.rent._proof_1 z) _ q103 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _
          (Playhouse.rent z) _ (fun i => Scenery.rent (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))))).toScenery) q151 q152 :); have q154 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q31 _ (d * Playhouse.rent z) _ (fun i => q94 (q101.run i) * Scenery.rent (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))))).toScenery) q149
          (Transfer.Prog.rep_read _ _ _ _ _ q150 _ q153) :); have q156 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q155 _ (fun i => Scenery.rods (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run
          (q101.run i))))))))))).toScenery * (Flyer.due (q12 (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i)))))))) (q12 (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i)))))))).y + Nat.cast (Finset.card
          (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))))).primes) * (Nat.cast 2 * (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run
          (q101.run i))))))))))).bar * Nat.cast (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))))).dial.n * (Flyer.boxOffice (q12 (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run
          (q101.run i)))))))) - Flyer.entry (q12 (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run i))))))))))) - q94 (q101.run i) * Scenery.rent (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run
          (q92.run (q101.run i))))))))))).toScenery) q112 (Transfer.Prog.rep_read _ _ _ _ _ q119 _ q154) :); have q157 := (Transfer.Prog.tr_readProp _ (fun ρ => Flyer.Backed ρ.1.1.2 ρ.1.2 ρ.2) _ _ q156 :);
          have q163 : (∀ (q158 : ShelfModel.Sample), Flyer.Backed (q12 (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run q158)))))))) (Scenery.rods (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run
            (q92.run (q101.run q158))))))))))).toScenery * Flyer.entry (q12 (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run q158))))))))) (Scenery.rods (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run
            (q73.run (q92.run (q101.run q158))))))))))).toScenery * (Flyer.due (q12 (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run q158)))))))) (q12 (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run
            (q101.run q158)))))))).y + Nat.cast (Finset.card (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run q158))))))))))).primes) * (Nat.cast 2 * (q2 (q5.run (q7.run (q11.run (q29.run (q36.run
            (q41.run (q64.run (q73.run (q92.run (q101.run q158))))))))))).bar * Nat.cast (q2 (q5.run (q7.run (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run q158))))))))))).dial.n * (Flyer.boxOffice (q12 (q29.run
            (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run q158)))))))) - Flyer.entry (q12 (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run q158))))))))))) - q94 (q101.run q158) * Scenery.rent (q2 (q5.run (q7.run
            (q11.run (q29.run (q36.run (q41.run (q64.run (q73.run (q92.run (q101.run q158))))))))))).toScenery)) := (fun (q158 : ShelfModel.Sample) => let q159 := (q73.run (q92.run (q101.run q158)) :); let q160 := (q41.run
          (q64.run q159) :); let q161 := (q36.run q160 :); (q0 _ (q8 (q11.run (q29.run q161))) (q30 q161) (q37 q160) (q42 (q64.run q159)) (q65 q159) (q74 (q92.run (q101.run q158))) (q93 (q101.run q158)) (q102 q158) :) :);
          have q164 := (Transfer.finish (Backed f (q105 * q106) q155) _ q157 q163 :); (Transfer.doneBase q101.stage _ q164 :) :); (Transfer.dischargeProof _ _ _ cp _ q100 q165 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q92.stage Type ℝ) q166 :) :); (Transfer.dischargeProof _ _ _ h _ q91 q168 :) :); (Transfer.dischargeProof _ _ _ y _ q72 q169 :) :); (Transfer.dischargeProof _ _ _ x _ q63 q170 :) :);
          (Transfer.dischargeProof _ _ _ room _ q40 q171 :) :); (Transfer.dischargeProof _ _ _ n _ q35 q172 :) :); (Transfer.dischargeProof _ _ _ m _ q28 q173 :) :); (Transfer.discharge _ _ q14 _ _ q10 q174 :) :);
          (Transfer.dischargeProof _ _ _ g _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.p q2 q3 q5))) q175 :) :);
          (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q177 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q179 :)
        exact Transfer.doneClose _ _ q181); rename_i qc0; clear f clearance fit qc0 dyad room d cp full g m n x y h; intro P g f m n room x y h d cp)
    have := g.laws
    have := g.harvest
    obtain ⟨save,b,rfl⟩ := cp
    exact f.rebate_back g.packets m n room x y h b
  refine stock fit b fit.normal.2.2.2 (by (set_option backward.isDefEq.respectTransparency false in
                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                           let q5 := Q 300000000
                                           let q6 := Tropic.Step.zero q4
                                           have q8 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q6 q5) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q5 true q2)
                                           let q9 := Tropic.Step.one q4
                                           have q10 := Tropic.Step.cmp_link q4 (Scale.v StageSize.R) q5 q9 (@And.right _ _ (@QS_cmp _)) q8
                                           have q11 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                           let q12 := Ej 0
                                           have q13 := @Iff.mp _ (¬Tropic.Cmp q4 q12 (Ej 50) q9) (@Iff.refl _) q11
                                           let q14 := Scale.v (EjS 50)
                                           let q15 := Tropic.Step.cost q4 q14
                                           let q16 := HB.ell (Slot.I (s f))
                                           let q17 := Tropic.Op.sub q4 q9 q16
                                           let q18 := Q 510000000
                                           have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           let q20 := Scale.v Ceiling
                                           let q21 := Tropic.Op.sub q4 2 q20
                                           let q22 := Tropic.Step.cost q4 (Scale.v StageSize.R)
                                           let q23 : (Tropic.Basis q4) := { base := 23, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q15) fun h => q9) (Tropic.fork q4 2 (fun h => q14)
                                                                              (Tropic.fork q4 3 (fun h => q17) fun h => Ej 50))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q18) fun h => Tropic.Op.sub q4 q12 (Ej 50)) (Tropic.fork q4 7
                                                                              (fun h => q12) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 q12 q18) fun h => 2)))) (Tropic.fork q4 14 (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q21)
                                             fun h => q20) (Tropic.fork q4 12 (fun h => Tropic.Op.sub q4 q20 q14) (Tropic.fork q4 13 (fun h => q16) fun h => q22))) (Tropic.fork q4 16 (Tropic.fork q4 15 (fun h => Scale.v StageSize.R)
                                             fun h => Tropic.Step.cost q4 q20) (Tropic.fork q4 17 (fun h => Advert.y f * Slot.nu (s f) + Playhouse.coeff z * Slot.self (s f)) (Tropic.fork q4 18 (fun h => Tropic.Step.cost q4 q12) fun h =>
                                             Tropic.Op.sub q4 2 (Scale.v StageSize.R))))) }
                                           have q24 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl)
                                           have q25 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q24)
                                           let q27 := Tropic.Step.two q4
                                           have q28 := Tropic.Mag.ofUnit _ _ q5 _ (Tropic.Mag.negUnit _ _ _ q24)
                                           have q31 := fun (q29 : Tropic.Good q4 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q29)
                                           have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q23 _ _ (@Tropic.spot_intro q4 q23 6 _ 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 4 (Ej 50) 23 rfl rfl) q12 _
                                             (@Tropic.spot_intro q4 q23 7 q12 23 rfl rfl) (@Tropic.Op.subRow q4 q12 _)) _ (@Tropic.Lin.rzNeg q4 q23 _ (@Tropic.Lin.radd q4 q23 _ _ (@Tropic.spot_intro q4 q23 8 _ 23 rfl rfl) q18 _
                                             (Tropic.spot_intro q4 q23 5 q18 23 rfl rfl) q12 _ (@Tropic.spot_intro q4 q23 7 q12 23 rfl rfl) (@Tropic.Op.subRow q4 q12 q18)))
                                           have q39 := Tropic.spot_intro q4 q23 6 (Tropic.Op.sub q4 q12 (Ej 50)) 23 rfl rfl
                                           have q40 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q12 (Ej 50))) (Tropic.Op.leSub q4 q12 (Ej 50)) (@And.left _ _ (@Ej_trigger _))
                                           have q41 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q12 q18)) (Tropic.Op.eqSub q4 q12 q18) (And.left (And.right (Ej_trigger 0)))
                                           have q42 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q4 q23 8 _ 23 rfl rfl) (Tropic.Step.of_zero _ _ false q41)
                                           have q43 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q39 q40) (Tropic.Pack.spot (Nat.pow 23 8)) q42
                                           have q45 := fun (q35 : ¬Tropic.Promo q4 true q18 (Ej 50)) => have q37 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q23 4 (Ej 50) 23 rfl rfl) q35 :);
                                             have q38 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q36) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q37 :);
                                             (Tropic.Lin.finish q4 q23 true q18 true (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q4 q23 5 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q43) 0
                                                (@Tropic.checked q4 q23 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q6 q18) (@And.left _ _ (@Q_large _))) :)
                                           have q46 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q45)
                                           have q47 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 510000000 rfl
                                           have q48 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q18 q9) (@Iff.refl _) (Q_gap q47)
                                           have q49 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q4 q23 5 q18 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 4 (Ej 50) 23 rfl rfl) q46 (Tropic.Step.cmp_z _ _ _ _ q48)
                                             (Tropic.Mag.twoMark q4 q5)
                                           have q50 := Tropic.checked q4 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 23 5)))))) 23 rfl rfl
                                           have q52 := fun (q26 : Tropic.Cmp q4 q27 q15 q9) => have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q23 0 q15 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) q26 q31
                                             (Tropic.Mag.twoMark q4 q5) :); have q33 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q23 0 q15 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q28 _ q32)
                                             (@Tropic.checked q4 q23 _ 23 rfl rfl) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q23 4 (Ej 50) 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) (@And.right _ _
                                             (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13) q33 :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) _ _
                                             (Tropic.spot_intro q4 q23 5 q18 23 rfl rfl) q48 q10 _ (Tropic.Mag.plus _ _ _ _ q34 _ q49) q50 :); (Tropic.Mag.finish _ _ q51 :)
                                           have q53 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q4 q23 0 q15 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 2 q14 23 rfl rfl) (Tropic.Step.cost_ub _ _ q52) q31 (Tropic.Mag.twoMark q4 q12)
                                           have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q23 _ (@Tropic.Lin.rscale q4 q23 _ _ (@Tropic.spot_intro q4 q23 9 _ 23 rfl rfl) q9 _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) 1 2
                                             (@Tropic.Op.castRow q4 2))) _ (@Tropic.Lin.rzNeg q4 q23 _ (@Tropic.Lin.radd q4 q23 q21 _ (@Tropic.spot_intro q4 q23 10 q21 23 rfl rfl) q20 _ (@Tropic.spot_intro q4 q23 11 q20 23 rfl rfl) _ _
                                             (@Tropic.spot_intro q4 q23 9 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ q20)))
                                           have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q23 _ (@Tropic.Lin.radd q4 q23 _ _ (@Tropic.spot_intro q4 q23 12 _ 23 rfl rfl) q14 _ (Tropic.spot_intro q4 q23 2 q14 23 rfl rfl) q20 _
                                             (@Tropic.spot_intro q4 q23 11 q20 23 rfl rfl) (@Tropic.Op.subRow q4 q20 q14))) _ (@Tropic.Lin.rzTimes q4 q23 _ (@Tropic.Lin.radd q4 q23 q17 _ (Tropic.spot_intro q4 q23 3 q17 23 rfl rfl) q16 _
                                             (@Tropic.spot_intro q4 q23 13 q16 23 rfl rfl) q9 _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) (@Tropic.Op.subRow q4 q9 q16)) 2)
                                           have q57 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q55 _ q56)
                                           have q59 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q23 16 _ 23 rfl rfl) (@Tropic.Mag.rightMark q4 _ q12 q20 (@Tropic.Mag.leftMark q4 _ _ q5 (@Tropic.Mag.rootMark q4 _)))
                                           have q61 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q23 9 2 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) _ _ (Tropic.Op.castRow q4 2)
                                           have q62 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q23 10 q21 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 11 q20 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 9 2 23 rfl rfl)
                                             (Tropic.Op.subRow q4 2 q20)
                                           have q63 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 q23 _ (@Tropic.Lin.radd q4 q23 q17 _ (Tropic.spot_intro q4 q23 3 q17 23 rfl rfl) q16 _ (Tropic.spot_intro q4 q23 13 q16 23 rfl rfl) q9 _
                                             (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) (@Tropic.Op.subRow q4 q9 q16))) 2
                                           have q64 := Tropic.Lin.rzPlus _ _ _ q61 _ (Tropic.Lin.rzPlus _ _ _ q62 _ q63)
                                           have q67 := @Iff.mp _ (Tropic.Good q4 true true q21) (Tropic.Op.leSub q4 2 q20) (Scale.two_le Ceiling)
                                           have q68 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q4 q23 10 q21 23 rfl rfl) q67
                                           have q71 := fun (q69 : ¬Tropic.Good q4 true false q17) => @Iff.mp (q16 < 1) _ (Tropic.Op.ltNot q4 q16 q9) (Slot.ell_lt (s f)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q9 q16)
                                             (@Tropic.Step.sign_cover q4 q17 q69))
                                           have q72 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q4 q23 3 q17 23 rfl rfl) (Classical.byContradiction q71)
                                           have q73 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) q72 2
                                           have q74 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q68 _ q73
                                           have q76 := fun (q60 : ¬Tropic.Promo q4 true q16 q20) => have q65 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q23 11 q20 23 rfl rfl) q60 :); have q66 := (Tropic.Lin.plus _ _ _ _ _
                                             (Tropic.Lin.ofZero _ _ true q16 _ q64) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q65 :);
                                             (Tropic.Lin.finish q4 q23 true q16 true (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.spot_intro q4 q23 13 q16 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 23 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 3)) 2))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q74) 1
                                                (@Tropic.checked q4 q23 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q6 q16) (@HB.ell_pos _)) :)
                                           have q77 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q76)
                                           have q80 := fun (q78 : Tropic.Good q4 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q4 true true q16) (Tropic.Op.ltNot q4 q6 q16) (HB.ell_pos (Slot.I (s f)))
                                             (Tropic.Step.of_zero q4 q16 true q78)
                                           have q81 := Tropic.spot_intro q4 q23 16 (Tropic.Step.cost q4 q20) 23 rfl rfl
                                           have q82 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q12 q20) q5)
                                           have q83 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q4 q23 11 q20 23 rfl rfl) _ _ q81 (Tropic.Step.cost_lb q4 q20) (Tropic.Step.cmp_link _ q27 _ _ q77 q80) q82
                                           have q85 := Tropic.Lin.rzPlus _ _ _ q61 _ (@Tropic.Lin.rzPlus q4 q23 _ q62 _ (@Tropic.Lin.radd q4 q23 _ _ (@Tropic.spot_intro q4 q23 12 _ 23 rfl rfl) q14 _
                                             (Tropic.spot_intro q4 q23 2 q14 23 rfl rfl) q20 _ (Tropic.spot_intro q4 q23 11 q20 23 rfl rfl) (@Tropic.Op.subRow q4 q20 q14)))
                                           have q86 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q23 10 q21 23 rfl rfl) q67
                                           have q87 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q85) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q86
                                           have q89 := Tropic.spot_intro q4 q23 12 (Tropic.Op.sub q4 q20 q14) 23 rfl rfl
                                           have q90 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q20 q14) rfl)
                                           have q93 := fun (q84 : ¬Tropic.Promo q4 true q9 q14) => have q88 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q23 2 q14 23 rfl rfl) q84 :); have q91 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q88 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q89 q90) :);
                                             (Tropic.Lin.finish q4 q23 true q9 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) (Tropic.Lin.plus _ _ _ _ _ q87 _ q91) 1 (@Tropic.checked q4 q23 _ 23 rfl rfl)
                                                (Tropic.Step.pos_one q4) :)
                                           have q94 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q93)
                                           have q99 := fun (q97 : ¬Tropic.Good q4 true false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q4 true true q16) (Tropic.Op.ltNot q4 q6 q16) (HB.ell_pos (Slot.I (s f))) (Tropic.Step.sign_cover _ _ q97)
                                           have q100 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q4 q23 13 q16 23 rfl rfl) (Classical.byContradiction q99)
                                           have q101 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 13)) q100 2
                                           have q102 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q4 q23 3 q17 23 rfl rfl) (Classical.byContradiction q71)
                                           have q103 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) q102 2
                                           have q119 := Tropic.spot_intro q4 q23 15 (Scale.v StageSize.R) 23 rfl rfl
                                           have q121 := Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q24)
                                           have q124 := fun (q122 : Tropic.Good q4 false false q22) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q122)
                                           have q132 := Tropic.Lin.rzPlus _ _ _ q61 _ (@Tropic.Lin.rzPlus q4 q23 _ (@Tropic.Lin.radd q4 q23 _ _ (@Tropic.spot_intro q4 q23 19 _ 23 rfl rfl) _ _ q119 _ _
                                             (Tropic.spot_intro q4 q23 9 2 23 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _ q63)
                                           have q134 := Tropic.spot_intro q4 q23 19 (Tropic.Op.sub q4 2 (Scale.v StageSize.R)) 23 rfl rfl
                                           have q135 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v StageSize.R))) (Tropic.Op.leSub q4 2 (Scale.v StageSize.R)) (Scale.two_le (QS 300000000))
                                           have q136 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q134 q135) _ q73
                                           have q138 := fun (q131 : ¬Tropic.Promo q4 true q16 (Scale.v StageSize.R)) => have q133 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q132) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 23 15))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q119 q131) :); (Tropic.Lin.finish q4 q23 true q16 true (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.spot_intro q4 q23 13 q16 23 rfl rfl)
                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                    (Nat.pow 23 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus
                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap
                                                                                                                    (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                    (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                    (Nat.pow 23 1))))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                    (Tropic.Pack.spot (Nat.pow 23 19))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 3)) 2)))
                                                                                                                    (Tropic.Lin.plus _ _ _ _ _ q133 _ q136) 1 (@Tropic.checked q4 q23 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 q6 q16)
                                             (HB.ell_pos (Slot.I (s f)))) :)
                                           have q139 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q138)
                                           have q140 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q12 q20) q5)
                                           have q141 := Tropic.Mag.weak _ _ _ _ _ _ q119 _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) (And.left (QS_cmp 300000000)) (Tropic.Step.cmp_link _ q27 _ _ q139 q80)
                                             (Tropic.Mag.rightMark _ _ _ _ q140)
                                           have q146 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q23 _ _ q24) _ (@Tropic.Mag.marked q4 q23 _ q12 _ (@Tropic.spot_intro q4 q23 18 _ 23 rfl rfl) (@Tropic.Mag.leftMark q4 _ q12 q20
                                             (@Tropic.Mag.leftMark q4 _ _ q5 q140)))
                                           have q148 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q4 q23 _ (@Tropic.Lin.radd q4 q23 _ _ (@Tropic.spot_intro q4 q23 8 _ 23 rfl rfl) q18 _
                                             (Tropic.spot_intro q4 q23 5 q18 23 rfl rfl) q12 _ (Tropic.spot_intro q4 q23 7 q12 23 rfl rfl) (@Tropic.Op.subRow q4 q12 q18)))
                                           have q152 := fun (q147 : ¬Tropic.Promo q4 true q18 q12) => have q149 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q23 7 q12 23 rfl rfl) q147 :); have q150 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q149 (Tropic.Pack.spot (Nat.pow 23 8)) q42 :);
                                             (Tropic.Lin.finish q4 q23 true q18 true (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q4 q23 5 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 23 7))) (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Lin.plus _ _ _ _ _ q148 _ q150) 0 (@Tropic.checked q4 q23 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q6 q18) (@And.left _ _
                                             (@Q_large _))) :)
                                           have q153 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q152)
                                           have q154 := Tropic.Step.cmp_link _ q27 _ _ q153 (Tropic.Step.cmp_z _ _ _ _ q48)
                                           have q155 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q4 q23 7 q12 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q23 18 _ 23 rfl rfl) (Tropic.Step.cost_lb q4 q12) q154 q82
                                           have q156 := Tropic.Mag.plus _ _ _ _ q155 _ (@Tropic.Mag.weak q4 q23 _ q27 q18 _ (Tropic.spot_intro q4 q23 5 q18 23 rfl rfl) q12 _ (Tropic.spot_intro q4 q23 7 q12 23 rfl rfl) q153
                                             (Tropic.Step.cmp_z _ _ _ _ q48) q82)
                                           have q157 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 5 q18 23 rfl rfl) q48 q10 _ (Tropic.Mag.plus _ _ _ _ q146 _ q156)
                                             (@Tropic.checked q4 q23 _ 23 rfl rfl)
                                           have q162 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q20 q14) rfl)
                                           have q175 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q93)
                                           have q180 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q4 q23 _ (@Tropic.Lin.radd q4 q23 q17 _ (Tropic.spot_intro q4 q23 3 q17 23 rfl rfl) q16 _
                                             (Tropic.spot_intro q4 q23 13 q16 23 rfl rfl) q9 _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) (@Tropic.Op.subRow q4 q9 q16)))
                                           have q182 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q4 q23 13 q16 23 rfl rfl) (Classical.byContradiction q99)
                                           have q186 := fun (q184 : Tropic.Good q4 true true q17) => @Iff.mp (q16 < 1) _ (Tropic.Op.ltNot q4 q16 q9) (Slot.ell_lt (s f)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q9 q16) q184)
                                           have q188 := fun (q179 : ¬Tropic.Cmp q4 q27 q17 q9) => have q181 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) q179 :); have q183 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q181 (Tropic.Pack.spot (Nat.pow 23 13)) q182 :);
                                             (Tropic.Lin.finish q4 q23 true q17 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q4 q23 3 q17 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 23 1))) (Tropic.Pack.spot (Nat.pow 23 13)))) (Tropic.Lin.plus _ _ _ _ _ q180 _ q183) 0 (@Tropic.checked q4 q23 _ 23 rfl rfl) q186 :)
                                           have q192 := fun (q189 : Tropic.Good q4 false false q17) => have q190 := (@Iff.mpr _ (Tropic.Good q4 true true q17) (Tropic.Op.leSub q4 q9 q16) (Tropic.Step.of_zero _ _ true q189) :);
                                             (@Iff.mp (q16 < 1) _ (Tropic.Op.ltNot q4 q16 q9) (Slot.ell_lt (s f)) q190 :)
                                           have q193 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q23 3 q17 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) (Classical.byContradiction q188) q192 (Tropic.Mag.twoMark q4 q12)
                                           have q197 := Tropic.checked q4 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) 23 rfl rfl
                                           have q199 := fun (q1 : ¬Scale.Mod Ceiling (cash f)) => have q129 := (fun (q120 : Tropic.Cmp q4 q27 q22 q9) => have q125 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (Tropic.spot_intro q4 q23 14 q22 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) q120 q124 (Tropic.Mag.twoMark q4 q20) :); have q126 := (Tropic.Mag.forceMark _ _ _ _ _
                                             (Tropic.spot_intro q4 q23 14 q22 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q121 _ q125) (@Tropic.checked q4 q23 _ 23 rfl rfl) :); have q127 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (@Tropic.spot_intro q4 q23 17 _ 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) (Fit.cash fit) (@Tropic.Step.cmp_z q4 q20 _ q9 q1) q126 :);
                                             have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q23 17 _ 23 rfl rfl) q1 q10 _ q127 (@Tropic.checked q4 q23 _ 23 rfl rfl) :);
                                             (Tropic.Mag.finish _ _ q128 :) :); have q130 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q4 q23 14 q22 23 rfl rfl) _ _ q119 (Tropic.Step.cost_ub _ _ q129) q124 q82 :);
                                             have q142 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q23 _ _ (Tropic.Mag.negUnit _ _ _ q24)) _ (Tropic.Mag.plus _ _ _ _ q130 _ q141) :); have q143 := (Tropic.Mag.forceMark _ _ _ _ _
                                             (Tropic.spot_intro q4 q23 14 q22 23 rfl rfl) _ q142 (@Tropic.checked q4 q23 _ 23 rfl rfl) :); have q144 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 q23 17 _ 23 rfl rfl) _ _
                                             (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) (Fit.cash fit) (@Tropic.Step.cmp_z q4 q20 _ q9 q1) q143 :); have q145 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) _ _
                                             (@Tropic.spot_intro q4 q23 17 _ 23 rfl rfl) q1 q10 _ q144 (@Tropic.checked q4 q23 _ 23 rfl rfl) :); have q159 := (fun (q58 : Tropic.Cmp q4 q27 q14 q21) => have q95 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (Tropic.spot_intro q4 q23 2 q14 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 10 q21 23 rfl rfl) q58 (Tropic.Step.cmp_link _ q27 _ _ q94 q10) q82 :); have q109 := (fun
                                             (q107 : Tropic.Good q4 true false q21) => Tropic.Step.cmp_link _ _ _ _ q58 (Tropic.Step.cmp_link _ q27 _ _ q94 q10) (Tropic.Step.sign_zero _ _ q107 q67) :); have q111 := (fun
                                             (q96 : ¬Tropic.Cmp q4 q27 q21 q20) => have q104 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q23 11 q20 23 rfl rfl) q96 :); have q105 := (Tropic.Lin.plus _ _ _ _ _
                                             (@Tropic.Lin.ofZero q4 q23 _ q21 _ q64) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q104 :); have q106 := (Tropic.Lin.plus _ _ _ _ _ q105 _ (Tropic.Lin.plus _ _ _ _ _ q101 _ q103) :);
                                             (Tropic.Lin.finish q4 q23 true q21 false (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q4 q23 10 q21 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 23 11)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 13)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 3)) 2))) q106 0
                                             (@Tropic.checked q4 q23 _ 23 rfl rfl) q109 :) :); have q112 := (Tropic.Step.cmp_link _ _ _ _ q58 (Tropic.Step.cmp_link _ q27 _ _ q94 q10) :); have q113 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (Tropic.spot_intro q4 q23 10 q21 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 11 q20 23 rfl rfl) (Classical.byContradiction q111) q112 q82 :); have q114 := (Tropic.Mag.plus _ _ _ _
                                             (@Tropic.Mag.weak q4 q23 _ q27 q15 _ (Tropic.spot_intro q4 q23 0 q15 23 rfl rfl) q14 _ (Tropic.spot_intro q4 q23 2 q14 23 rfl rfl) (Tropic.Step.cost_ub _ _ q52) q31 q82) _
                                             (Tropic.Mag.plus _ _ _ _ q95 _ q113) :); have q115 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q59 _ q83) _ q114 :); have q116 := (Tropic.Mag.forceMark _ _ _ _ _
                                             (Tropic.spot_intro q4 q23 0 q15 23 rfl rfl) _ q115 (@Tropic.checked q4 q23 _ 23 rfl rfl) :); have q117 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q23 4 (Ej 50) 23 rfl rfl) _ _
                                             (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13) q116 :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                             (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 4 (Ej 50) 23 rfl rfl) q13 q10 _ q117 (@Tropic.checked q4 q23 _ 23 rfl rfl) :); have q158 := (Tropic.Mag.joinOut _ _ _ _
                                             (Tropic.Mag.joinOut _ _ _ _ q118 q145) q157 :); (Tropic.Mag.finish _ _ q158 :) :); have q160 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q4 q23 10 q21 23 rfl rfl) q159 :);
                                             have q161 := (Tropic.Lin.plus _ _ _ _ _ q57 (Tropic.Pack.spot (Nat.pow 23 10)) q160 :); have q169 := (fun (q163 : Tropic.Cmp q4 q27 q14 q16) => have q164 := (Tropic.Mag.plus _ _ _ _
                                             (Tropic.Mag.plus _ _ _ _ q59 _ q83) _ (@Tropic.Mag.plus q4 q23 _ _ (@Tropic.Mag.weak q4 q23 _ q27 q15 _ (Tropic.spot_intro q4 q23 0 q15 23 rfl rfl) q14 _
                                             (Tropic.spot_intro q4 q23 2 q14 23 rfl rfl) (Tropic.Step.cost_ub _ _ q52) q31 q82) _ (@Tropic.Mag.plus q4 q23 _ _ (@Tropic.Mag.weak q4 q23 _ q27 q16 _
                                             (Tropic.spot_intro q4 q23 13 q16 23 rfl rfl) q20 _ (Tropic.spot_intro q4 q23 11 q20 23 rfl rfl) q77 q80 q82) _ (@Tropic.Mag.weak q4 q23 _ q27 q14 _
                                             (Tropic.spot_intro q4 q23 2 q14 23 rfl rfl) q16 _ (Tropic.spot_intro q4 q23 13 q16 23 rfl rfl) q163 (Tropic.Step.cmp_link _ q27 _ _ q94 q10) q82))) :);
                                             have q165 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q23 0 q15 23 rfl rfl) _ q164 (@Tropic.checked q4 q23 _ 23 rfl rfl) :); have q166 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (Tropic.spot_intro q4 q23 4 (Ej 50) 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13) q165 :);
                                             have q167 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 4 (Ej 50) 23 rfl rfl) q13 q10 _ q166
                                             (@Tropic.checked q4 q23 _ 23 rfl rfl) :); have q168 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q167 q145) q157 :); (Tropic.Mag.finish _ _ q168 :) :);
                                             have q170 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q23 13 q16 23 rfl rfl) q169 :); have q171 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 23 13))) q170 2 :); have q177 := (fun (q54 : ¬Tropic.Cmp q4 q27 q14 q17) => have q172 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q23 3 q17 23 rfl rfl) q54 :);
                                             have q173 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q172 2 :); have q174 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 12))
                                             (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q89 q162) _ (Tropic.Lin.plus _ _ _ _ _ q171 _ q173) :); (Tropic.Lin.finish q4 q23 true q14 true (Tropic.Pack.spot (Nat.pow 23 2))
                                             (Tropic.spot_intro q4 q23 2 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                             (Nat.pow 23 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10))
                                             (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) 2))) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 23 12)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) 2))))
                                             (Tropic.Lin.plus _ _ _ _ _ q161 _ q174) 0 (@Tropic.checked q4 q23 _ 23 rfl rfl) q175 :) :); have q178 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q23 2 q14 23 rfl rfl) _ _
                                             (Tropic.spot_intro q4 q23 3 q17 23 rfl rfl) (Classical.byContradiction q177) (Tropic.Step.cmp_link _ q27 _ _ q94 q10) (Tropic.Mag.twoMark q4 q12) :); have q194 := (Tropic.Mag.plus _ _ _ _
                                             (Tropic.Mag.plus _ _ _ _ q25 _ q53) _ (Tropic.Mag.plus _ _ _ _ q178 _ q193) :); have q195 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 23 rfl rfl) _ q194
                                             (@Tropic.checked q4 q23 _ 23 rfl rfl) :); have q196 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q23 4 (Ej 50) 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) (And.right
                                             (EjS_cmp 50)) (Tropic.Step.cmp_z _ _ _ _ q13) q195 :); have q198 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q23 1 q9 23 rfl rfl) _ _ (Tropic.spot_intro q4 q23 4
                                             (Ej 50) 23 rfl rfl) q13 q10 _ q196 q197 :); (Tropic.Mag.finish _ _ q198 :)
                                           exact Classical.byContradiction q199)) ?_ ?_
  · rw [z.unit_par]; exact fit.entry.symm.le
  · rw [sub_div,z.unit_rent,mul_div_cancel_right₀ _ z.rent_pos.ne',add_div]
    have e := fit.due fit.normal.2.1
    rw [fare,f.exact_factor dyad,one_mul] at e
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 : (Hy ℝ) := hnatCast (Playhouse.n z) ^ 2
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 := hnatCast (HFinset.card (Playhouse.primes z)) * (2 * Playhouse.bar z * hnatCast (Playhouse.n z) * (boxOffice f - entry f)) / q2
     let q5 := due f (Advert.y f) / q2 + q4 - d
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := q5 - cash f
     let q10 := max q9 0
     let q11 := Tropic.Op.sub q8 q10 (Tropic.Step.zero q8)
     let q12 := Tropic.Step.one q8
     let q13 : (Tropic.Basis q8) := { base := 35, env := Tropic.fork q8 8 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => due f (Advert.y f) / q2 - (Advert.y f * Slot.nu (s f) + Playhouse.coeff z * Slot.self (s f) + Slot.t
                                        (s f) * Slot.nu (s f) * (NF.rd (Playhouse.k z) / 2))) fun h => q12) (Tropic.fork q8 2 (fun h => q10) fun h => q11)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => due f (Advert.y f) / q2) fun h => q4)
                                        (Tropic.fork q8 6 (fun h => due f (Advert.y f) / q2 + q4) (Tropic.fork q8 7 (fun h => q5) fun h => d)))) (Tropic.fork q8 12 (Tropic.fork q8 10 (Tropic.fork q8 9 (fun h => q9) fun h =>
       Advert.y f * Slot.nu (s f) + Playhouse.coeff z * Slot.self (s f)) (Tropic.fork q8 11 (fun h => Tropic.Op.sub q8 q10 q9) fun h => Tropic.Step.zero q8)) (Tropic.fork q8 14 (Tropic.fork q8 13 (fun h => Slot.t (s f) * Slot.nu
       (s f) * (NF.rd (Playhouse.k z) / 2) - d) fun h => Slot.t (s f) * Slot.nu (s f) * (NF.rd (Playhouse.k z) / 2)) (Tropic.fork q8 15 (fun h => Tropic.Op.sub q8 (max (Slot.t (s f) * Slot.nu (s f) * (NF.rd (Playhouse.k z) / 2) - d) 0)
       (Slot.t (s f) * Slot.nu (s f) * (NF.rd (Playhouse.k z) / 2) - d)) (Tropic.fork q8 16 (fun h => max (Slot.t (s f) * Slot.nu (s f) * (NF.rd (Playhouse.k z) / 2) - d) 0) fun h => Advert.y f * Slot.nu
       (s f) + Playhouse.coeff z * Slot.self (s f) + Slot.t (s f) * Slot.nu (s f) * (NF.rd (Playhouse.k z) / 2))))) }
     have q14 := Tropic.spot_intro q8 q13 4 (due f (Advert.y f) / q2) 35 rfl rfl
     have q15 := Tropic.spot_intro q8 q13 6 (due f (Advert.y f) / q2 + q4) 35 rfl rfl
     have q16 := @Eq.refl (Obj.El (fixed ℝ)) (due f (Advert.y f) / q2 + q4)
     have q17 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q8 q13 5 q4 35 rfl rfl) _ _ q15 q16
     have q18 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q8 q13 q5 _ (@Tropic.spot_intro q8 q13 7 q5 35 rfl rfl) d _ (@Tropic.spot_intro q8 q13 8 d 35 rfl rfl) _ _ q15 (@Tropic.Op.subRow q8 _ d))
     have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q13 _ (@Tropic.Lin.radd q8 q13 q9 _ (@Tropic.spot_intro q8 q13 9 q9 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q13 10 _ 35 rfl rfl) q5 _ (@Tropic.spot_intro q8 q13 7 q5 35 rfl rfl)
       (@Tropic.Op.subRow q8 q5 _))) _ (@Tropic.Lin.radd q8 q13 _ _ (@Tropic.spot_intro q8 q13 11 _ 35 rfl rfl) q9 _ (@Tropic.spot_intro q8 q13 9 q9 35 rfl rfl) q10 _ (@Tropic.spot_intro q8 q13 2 q10 35 rfl rfl)
       (@Tropic.Op.subRow q8 q10 q9))
     have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18) _ q19
     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q13 _ (@Tropic.Lin.radd q8 q13 q11 _ (@Tropic.spot_intro q8 q13 3 q11 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q13 12 _ 35 rfl rfl) q10 _
       (@Tropic.spot_intro q8 q13 2 q10 35 rfl rfl) (@Tropic.Op.subRow q8 q10 _))) _ (@Tropic.Lin.radd q8 q13 _ _ (@Tropic.spot_intro q8 q13 13 _ 35 rfl rfl) d _ (@Tropic.spot_intro q8 q13 8 d 35 rfl rfl) _ _
       (@Tropic.spot_intro q8 q13 14 _ 35 rfl rfl) (@Tropic.Op.subRow q8 _ d))
     have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q13 _ (@Tropic.Lin.radd q8 q13 _ _ (@Tropic.spot_intro q8 q13 15 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q13 13 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q13 16 _ 35 rfl rfl)
       (@Tropic.Op.subRow q8 _ _))) _ (@Tropic.Lin.rzPlus q8 q13 _ (@Tropic.Lin.radd q8 q13 _ _ (@Tropic.spot_intro q8 q13 10 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q13 14 _ 35 rfl rfl) _ _
       (@Tropic.spot_intro q8 q13 17 _ 35 rfl rfl) rfl) _ (@Tropic.Lin.radd q8 q13 _ _ (@Tropic.spot_intro q8 q13 0 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q13 17 _ 35 rfl rfl) _ _ q14 (@Tropic.Op.subRow q8 _ _)))
     have q23 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22)
     have q24 := Tropic.spot_intro q8 q13 12 (Tropic.Step.zero q8) 35 rfl rfl
     have q25 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q8)
     have q26 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ q24 (Tropic.Step.of_zero _ _ false q25)
     have q29 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q8 q13 _ (@Tropic.Lin.radd q8 q13 q11 _ (@Tropic.spot_intro q8 q13 3 q11 35 rfl rfl) _ _ q24 q10 _ (Tropic.spot_intro q8 q13 2 q10 35 rfl rfl)
       (@Tropic.Op.subRow q8 q10 _)))
     have q30 := Tropic.Lin.ofGood _ _ false q10 false _ _ q24 rfl
     have q35 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
     have q36 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 300000000) (Q 400000000) q12) (@Iff.refl _) (Q_gap q35)
     have q37 := Tropic.Step.cmp_link q8 (Scale.v (Playhouse.high z).h) (Q 400000000) q12 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q36)
     let q41 := Tropic.Step.two q8
     have q48 := Tropic.checked q8 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 2)) 1))) 35 rfl rfl
     have q72 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q8 q13 15 _ 35 rfl rfl) (@Tropic.Op.maxX q8 _ _)
     have q86 := Tropic.spot_intro q8 q13 0 (due f (Advert.y f) / q2 - (Advert.y f * Slot.nu (s f) + Playhouse.coeff z * Slot.self (s f) + Slot.t (s f) * Slot.nu (s f) * (NF.rd (Playhouse.k z) / 2))) 35 rfl rfl
     have q87 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v Ceiling) q12 (due f (Advert.y f) / q2 - (Advert.y f * Slot.nu (s f) + Playhouse.coeff z * Slot.self (s f) + Slot.t (s f) * Slot.nu (s f) * (NF.rd (Playhouse.k z) / 2)))) (@Iff.refl _) e
     have q88 := Tropic.checked q8 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))))) 35 rfl rfl
     have q90 := fun (q1 : ¬AlmostLE (Scale.v Ceiling) q5 (cash f)) => have q34 := (fun (q33 : ¬Tropic.Cmp q8 (Scale.v Ceiling) q12 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q38 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q34) q37 :); have q40 := (fun (q28 : Tropic.Good q8 false false q11) => have q31 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q8 q13 3 q11 35 rfl rfl) q28 :);
       have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 12)) q30 (Tropic.Pack.spot (Nat.pow 35 3)) q31 :); (Tropic.Lin.finish q8 q13 false q10 false (Tropic.Pack.spot (Nat.pow 35 2))
       (Tropic.spot_intro q8 q13 2 q10 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q32) 0 (@Tropic.checked q8 q13 _ 35 rfl rfl) q38 :) :);
       have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q13 1 q12 35 rfl rfl) _ _ (Tropic.spot_intro q8 q13 2 q10 35 rfl rfl) (Classical.byContradiction q34) q37 (Tropic.Mag.rootMark q8 (Scale.v Ceiling)) :); have q50 := (fun
       (q45 : ¬Tropic.Cmp q8 q41 q10 q11) => have q46 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q13 3 q11 35 rfl rfl) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 12)) q30
       (Tropic.Pack.spot (Nat.pow 35 3)) q46 :); (Tropic.Lin.finish q8 q13 false q10 false (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q8 q13 2 q10 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 3))))
       (Tropic.Lin.plus _ _ _ _ _ q29 _ q47) 0 q48 q38 :) :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q13 2 q10 35 rfl rfl) _ _ (Tropic.spot_intro q8 q13 3 q11 35 rfl rfl) (Classical.byContradiction q50) q38
       (Tropic.Mag.twoMark q8 (Scale.v Ceiling)) :); have q54 := (fun (q27 : Tropic.Promo q8 true q11 q4) => have q42 := (Tropic.Step.cmp_link _ q41 _ _ (Tropic.Step.promo_cmp _ _ _ _ q27) q40 :); have q44 := (Tropic.Mag.weak _ _ _ q41 _ _
       (Tropic.spot_intro q8 q13 3 q11 35 rfl rfl) _ _ (Tropic.spot_intro q8 q13 5 q4 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q27) q40 (Tropic.Mag.twoMark q8 (Scale.v Ceiling)) :); have q52 := (Tropic.Mag.plus _ _ _ _ q43 _
       (Tropic.Mag.plus _ _ _ _ q44 _ q51) :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q13 5 q4 35 rfl rfl) _ _ (Tropic.spot_intro q8 q13 1 q12 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
       (@Fit.adjust z f qi1 fit y)) q42 _ q52 (@Tropic.checked q8 q13 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q53 :) :); have q55 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q13 5 q4 35 rfl rfl) q54 :);
       have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 12)) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q23) _ q56 :);
       have q63 := (fun (q58 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q10 q9)) => have q59 := (Tropic.Op.maxComp q8 q9 (Tropic.Step.zero q8) q58 :); have q60 := (Tropic.Lin.ofGood _ _ false q10 false _ _
       (Tropic.spot_intro q8 q13 3 q11 35 rfl rfl) q59 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 12)) q30 (Tropic.Pack.spot (Nat.pow 35 3)) q60 :); (Tropic.Lin.finish q8 q13 false q10 false (Tropic.Pack.spot
       (Nat.pow 35 2)) (Tropic.spot_intro q8 q13 2 q10 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q61) 0 q48 q38 :) :); have q64 := (Tropic.Step.of_zero _ _ true
       (Classical.byContradiction q63) :); have q65 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q8 q13 11 _ 35 rfl rfl) q64 :); have q69 := (fun (q66 : Tropic.Promo q8 true q11 (max (Slot.t (s f) * Slot.nu (s f) * (NF.rd
       (Playhouse.k z) / 2) - d) 0)) => have q67 := (Tropic.Mag.plus _ _ _ _ q43 _ (@Tropic.Mag.plus q8 q13 _ _ (@Tropic.Mag.weak q8 q13 _ q41 q11 _ (Tropic.spot_intro q8 q13 3 q11 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q13 16 _ 35 rfl rfl)
       (@Tropic.Step.promo_cmp q8 q11 _ _ q66) q40 (Tropic.Mag.twoMark q8 (Scale.v Ceiling))) _ q51) :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 q13 16 _ 35 rfl rfl) _ _
       (Tropic.spot_intro q8 q13 1 q12 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) full) (@Tropic.Step.cmp_link q8 q41 q11 _ (@Tropic.Step.promo_cmp q8 q11 _ _ q66) q40) _ q67 (@Tropic.checked q8 q13 _ 35 rfl rfl) :);
       (Tropic.Mag.finish _ _ q68 :) :); have q70 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q8 q13 16 _ 35 rfl rfl) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) q65
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))) q70 :); have q81 := (fun (q76 : Tropic.Good q8 true true q11) => have q77 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxY q8 q9 (Tropic.Step.zero q8)) q76 :);
       have q78 := (Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q8 q13 3 q11 35 rfl rfl) q77 :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 12)) q30 (Tropic.Pack.spot (Nat.pow 35 3)) q78 :);
       (Tropic.Lin.finish q8 q13 false q10 false (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q8 q13 2 q10 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3))
       (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 3))))
       (Tropic.Lin.plus _ _ _ _ _ q29 _ q79) 0 q48 q38 :) :); have q83 := (fun (q6 : ¬Tropic.Promo q8 true q11 (due f (Advert.y f) / q2 - (Advert.y f * Slot.nu (s f) + Playhouse.coeff z * Slot.self (s f) + Slot.t (s f) * Slot.nu
       (s f) * (NF.rd (Playhouse.k z) / 2)))) => have q73 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q8 q13 0 _ 35 rfl rfl) q6 :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 15)) q72 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 35 0))) q73 :); have q75 := (Tropic.Lin.plus _ _ _ _ _ q57 _ (Tropic.Lin.plus _ _ _ _ _ q71 _ q74) :); (Tropic.Lin.finish q8 q13 true q11 true (Tropic.Pack.spot (Nat.pow 35 3))
       (@Tropic.spot_intro q8 _ 3 q11 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot
       (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 35 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot
       (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 35 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))))) q75 0 (@Tropic.checked q8 q13 _ 35 rfl rfl) q81 :) :); have q84 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q83) :);
       have q85 := (Tropic.Mag.plus _ _ _ _ q43 _ (@Tropic.Mag.plus q8 q13 _ _ (@Tropic.Mag.weak q8 q13 _ q41 q11 _ (Tropic.spot_intro q8 q13 3 q11 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q13 0 _ 35 rfl rfl) q84 q40 (Tropic.Mag.twoMark q8
       (Scale.v Ceiling))) _ q51) :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ q86 _ _ (Tropic.spot_intro q8 q13 1 q12 35 rfl rfl) q87 (Tropic.Step.cmp_link _ q41 _ _ q84 q40) _ q85 q88 :); (Tropic.Mag.finish _ _ q89 :)
     exact Classical.byContradiction q90)

end Advert

end OAI.NumberTheory.EllipticRank.Casting
