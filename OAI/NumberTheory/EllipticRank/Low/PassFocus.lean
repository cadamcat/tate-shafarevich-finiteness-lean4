-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Preflight

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX OAI.NumberTheory.RankCircuits.Square
set_option synthInstance.maxSize 4096

namespace Render

variable {z : Plates false} {ρ : Scope z.toParams} {o : KitParts ρ.drop}
variable (F : Render z ρ o)
include F

set_option maxHeartbeats 300000
variable [Pages z]

set_option maxHeartbeats 4000000 in
theorem getLensPage : LensPage o.out where
  lo_surj := by
    intro s t p k h1
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @LensPage.lo_surj _ _ (@Pages.toLensPage _ _ qi1) _ _ _ _ h1
     exact Sends.atHigh _ q1 (@Rules.epi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@lo z ρ o F s t p)))
  hi_surj := by
    intro s t p k h1
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @LensPage.hi_surj _ _ (@Pages.toLensPage _ _ qi1) _ _ _ _ h1
     exact Sends.atHigh _ q1 (@Rules.epi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@hi z ρ o F s t p)))
  dim_Lens_mass := by
    intro s t p k h1
    (suffices q0 : Scale.Mod ρ.L (Slot.t s * Slot.nu t * HPrime.log p) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @LensPage.dim_Lens_mass _ _ (@Pages.toLensPage _ _ qi1) _ _ _ _ h1
        have q2 := @Portal.dim z.G ρ.L (Chassis.sigX z.toChassis) (Chassis.sigX (KitParts.out o).toChassis) (Chassis.H z.toChassis) (Chassis.H (KitParts.out o).toChassis) (Plates.Lens z s t p) (Plates.Lens (KitParts.out o) s t p) F.tune
          (F.Lens s t p)
        have q3 := Rules.span_eq q2 (unit_mul _ (@Tune.fix_res z.G _ F.tune _ q0))
        exact Sends.atHigh _ q1 q3))
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Slot.t s * Slot.nu t
     let q3 := q2 * HPrime.log p
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q5 := (KitParts.out o).toParams
     let q6 := q5.toSettings
     have q7 := @And.left (Much 2 1 (Scale.v q6.G)) (q6.h < q6.G ∧ q6.G ≤ q6.sharp) (Settings.on_G q6)
     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
     let q10 := Tropic.Step.two q9
     let q11 := Scale.v ρ.L
     let q12 := Tropic.Step.one q9
     have q13 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q11 q12) (Iff.refl (¬Grow 2 (Scale.v q6.G) 1)) q7
     let q14 := z.toSettings
     have q15 := Tropic.Step.cmp_link q9 (Scale.v q14.sharp) q11 q12 (And.right (@And.right _ _ (Settings.on_G q6))) (Tropic.Step.cmp_z _ _ _ _ q13)
     let q16 := HB.ell (Slot.I t)
     let q17 := Slot.t t * Slot.ell t
     let q18 := (Slot.a t)⁻¹
     let q19 := Slot.mu t / Slot.a t
     let q20 := Params.slotCap q5
     let q21 := Scale.v (Scale.of 2 Scale.instBot._proof_1)
     let q22 := Tropic.Op.sub q9 (Slot.nu t) q19
     let q23 := Params.floorWide q5
     let q24 := Scale.v (Params.d q5)
     let q25 := Scale.v q14.h
     let q26 := Tropic.Op.sub q9 (Scale.v ⊥) q21
     let q27 := Scale.v q14.r
     let q28 := Tropic.Op.sub q9 2 q27
     let q29 := Slot.mu t / Slot.b t
     let q30 := Tropic.Op.sub q9 q29 (Slot.nu t)
     let q31 := HB.b (Slot.I t)
     let q32 := HB.a (Slot.I t)
     let q33 : (Tropic.Basis q9) := { base := 41, env := Tropic.fork q9 19 (Tropic.fork q9 9 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q3) (Tropic.fork q9 2 (fun h => Slot.t s) (Tropic.fork q9 3 (fun h =>
                                        Slot.nu t) fun h => q2))) (Tropic.fork q9 6 (Tropic.fork q9 5 (fun h => HPrime.log p) fun h => Slot.t t) (Tropic.fork q9 7 (fun h => q16) (Tropic.fork q9 8 (fun h => q17) fun h => q18))))
                                        (Tropic.fork q9 14 (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => q19) fun h => Tropic.Step.cost q9 q20) (Tropic.fork q9 12 (fun h => q20) (Tropic.fork q9 13 (fun h => q21) fun h => q22)))
                                        (Tropic.fork q9 16 (Tropic.fork q9 15 (fun h => q23) fun h => Tropic.Step.cost q9 q23) (Tropic.fork q9 17 (fun h => q24) (Tropic.fork q9 18 (fun h => Tropic.Step.cost q9 q24) fun h => q14.bar)))))
                                        (Tropic.fork q9 29 (Tropic.fork q9 24 (Tropic.fork q9 21 (Tropic.fork q9 20 (fun h => q25) fun h => Tropic.Step.cost q9 q25) (Tropic.fork q9 22 (fun h => q11) (Tropic.fork q9 23 (fun h =>
       Tropic.Step.cost q9 q11) fun h => 2))) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h => Tropic.Op.sub q9 q12 q16) fun h => Tropic.Op.sub q9 (Scale.v ⊥) 2) (Tropic.fork q9 27 (fun h => Scale.v ⊥) (Tropic.fork q9 28 (fun h => q26)
       fun h => Tropic.Op.sub q9 (Slot.t s) q20)))) (Tropic.fork q9 34 (Tropic.fork q9 31 (Tropic.fork q9 30 (fun h => Tropic.Op.sub q9 q18 q20) fun h => Tropic.Op.sub q9 (Slot.t t) q20) (Tropic.fork q9 32 (fun h => Tropic.Step.cost q9 q27)
       (Tropic.fork q9 33 (fun h => q27) fun h => q28))) (Tropic.fork q9 36 (Tropic.fork q9 35 (fun h => q30) fun h => q29) (Tropic.fork q9 37 (fun h => Tropic.Op.sub q9 q31 q32) (Tropic.fork q9 38 (fun h => q32) fun h => q31))))) }
     have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q33 0 q12 41 rfl rfl)
     let q35 := Scale.v q6.u
     let q36 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q11 q20) q23) q24) q27) q25) q35
     have q37 := Tropic.Mag.ofUnit _ _ q36 _ (Tropic.Mag.negUnit _ _ _ q34)
     have q38 := Tropic.spot_intro q9 q33 3 (Slot.nu t) 41 rfl rfl
     let q45 := Tropic.Step.zero q9
     have q47 := fun (q44 : Tropic.Good q9 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q9 true true (Slot.t t)) (Tropic.Op.ltNot q9 q45 (Slot.t t)) (Slot.t_pos t) (Tropic.Step.of_zero q9 (Slot.t t) true q44)
     have q50 := fun (q48 : Tropic.Good q9 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q9 true true q16) (Tropic.Op.ltNot q9 q45 q16) (HB.ell_pos (Slot.I t)) (Tropic.Step.of_zero q9 q16 true q48)
     have q51 := Tropic.Step.prod_nz q9 (Slot.t t) q16 q17 rfl q47 q50
     have q52 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q33 6 (Slot.t t) 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 7 q16 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 8 q17 41 rfl rfl) rfl q51
     have q55 := fun (q53 : Tropic.Good q9 false false q18) => @Iff.mp (0 < q32) (¬Tropic.Good q9 true true q32) (Tropic.Op.ltNot q9 q45 q32) (HB.a_pos (Slot.I t)) (@Iff.mp _ _ (@Tropic.Step.inv_good q9 q32 q18 rfl _ _)
       (@Tropic.Step.of_zero q9 q18 _ q53))
     have q56 := Tropic.Step.prod_nz q9 q17 q18 q19 (Tropic.Op.divRow q9 q17 q32) q51 q55
     have q57 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q33 8 q17 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 9 q18 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 10 q19 41 rfl rfl) (Tropic.Op.divRow q9 q17 q32) q56
     have q58 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q36 _ q52) _ (Tropic.Mag.ofUnit _ _ q36 _ q57)
     have q59 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q9 q36 _ q25 (@Tropic.Mag.leftMark q9 q36 _ q35 (@Tropic.Mag.rootMark q9 q36)))
     have q60 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q59)
     have q61 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q33 11 _ 41 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q60)
     have q62 := @Iff.mp _ (¬Tropic.Cmp q9 q35 q20 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q5)))
     have q63 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q33 12 q20 41 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 11 _ 41 rfl rfl) (Tropic.Step.cost_lb q9 q20) (Tropic.Step.cmp_z _ _ _ _ q62) (Tropic.Mag.twoMark q9 q36)
     have q64 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q61 3) _ (Tropic.Mag.times _ _ _ _ q63 3)
     have q66 := Tropic.spot_intro q9 q33 5 (HPrime.log p) 41 rfl rfl
     have q72 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q33 24 2 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 0 q12 41 rfl rfl) _ _ (Tropic.Op.castRow q9 2)
     have q73 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 25 _ 41 rfl rfl) q16 _ (Tropic.spot_intro q9 q33 7 q16 41 rfl rfl) q12 _
       (Tropic.spot_intro q9 q33 0 q12 41 rfl rfl) (@Tropic.Op.subRow q9 q12 q16))) 2
     have q74 := Tropic.spot_intro q9 q33 27 (Scale.v ⊥) 41 rfl rfl
     have q75 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q33 28 q26 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 13 q21 41 rfl rfl) _ _ q74 (Tropic.Op.subRow q9 (Scale.v ⊥) q21)
     have q76 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 26 _ 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 24 2 41 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 27 _ 41 rfl rfl)
       (@Tropic.Op.subRow q9 _ _))) _ q75
     have q77 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q72 _ q73) _ q76
     have q80 := fun (q78 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q12 q16)) => @Iff.mp (q16 < 1) _ (Tropic.Op.ltNot q9 q16 q12) (Slot.ell_lt t) (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q12 q16) (@Tropic.Step.sign_cover q9 _ q78))
     have q81 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q9 q33 25 _ 41 rfl rfl) (Classical.byContradiction q80)
     have q82 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 25)) q81 2
     have q83 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q77) _ q82
     have q84 := Tropic.spot_intro q9 q33 26 (Tropic.Op.sub q9 (Scale.v ⊥) 2) 41 rfl rfl
     have q85 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q9 _ _) Scale.v_bot)
     have q87 := @Iff.mp _ (Tropic.Good q9 false false q26) (Tropic.Op.eqSub q9 (Scale.v ⊥) q21) rfl
     have q88 := Tropic.Lin.ofGood q9 q33 true q16 true q26 (Tropic.Pack.spot (Nat.pow 41 28)) (Tropic.spot_intro q9 q33 28 q26 41 rfl rfl) (Tropic.Step.of_zero _ _ true q87)
     have q92 := fun (q71 : ¬Tropic.Promo q9 true q16 q21) => have q86 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q33 13 q21 41 rfl rfl) q71 :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 41 13))) q86 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 28))) q88 :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 26)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q84 q85) _ q89 :);
       (Tropic.Lin.finish q9 q33 true q16 true (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.spot_intro q9 q33 7 q16 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 41 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 0)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 25))
          (Tropic.Pack.spot (Nat.pow 41 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 26)) (Tropic.Pack.spot
          (Nat.pow 41 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 28)) (Tropic.Pack.spot (Nat.pow 41 13))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 41 27)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 25)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 26)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 13))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 41 28)))))) (Tropic.Lin.plus _ _ _ _ _ q83 _ q90) 1 (@Tropic.checked q9 q33 _ 41 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 q45 q16) (HB.ell_pos (Slot.I t))) :)
     have q93 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q92)
     have q94 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q33 13 q21 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 0 q12 41 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q10 _ _ q93 q50)
       (Tropic.Mag.twoMark q9 q36)
     have q97 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Slot.t s) q20)) (Tropic.Op.leSub q9 (Slot.t s) q20) (@And.right _ _ (@And.right _ _ (@Params.Pairing.low q5 s t p k h1)))
     have q98 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (@Tropic.spot_intro q9 q33 29 _ 41 rfl rfl) q97
     have q102 := fun (q95 : ¬Tropic.Promo q9 true (Slot.t s) q20) => have q96 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q33 12 q20 41 rfl rfl) q95 :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 41 12))) q96 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 29))) q98 :); have q100 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q33 _ _ _ (@Tropic.Lin.radd q9 q33 _ _
       (@Tropic.spot_intro q9 q33 29 _ 41 rfl rfl) q20 _ (Tropic.spot_intro q9 q33 12 q20 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 2 (Slot.t s) 41 rfl rfl) (@Tropic.Op.subRow q9 _ q20))) _ q99 :);
       (Tropic.Lin.finish q9 q33 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 41 2)) (Tropic.spot_intro q9 q33 2 (Slot.t s) 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 29))
          (Tropic.Pack.spot (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 29))))) q100 0
          (@Tropic.checked q9 q33 _ 41 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q9 q45 _) (@Slot.t_pos s)) :)
     have q103 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q102)
     have q106 := fun (q104 : Tropic.Good q9 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q9 true true (Slot.t s)) (Tropic.Op.ltNot q9 q45 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q9 (Slot.t s) true q104)
     have q107 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q33 2 (Slot.t s) 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 12 q20 41 rfl rfl) q103 q106 (Tropic.Mag.twoMark q9 q36)
     have q108 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q33 7 q16 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 13 q21 41 rfl rfl) q93 q50 (Tropic.Mag.twoMark q9 q36)
     have q111 := Tropic.Lin.ofZero _ _ false (Slot.nu t) _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 q22 _ (Tropic.spot_intro q9 q33 14 q22 41 rfl rfl) q19 _ (Tropic.spot_intro q9 q33 10 q19 41 rfl rfl) _ _ q38
       (@Tropic.Op.subRow q9 _ q19)))
     let q114 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q11 q27) q25) q20) q23) q24) q35
     have q117 := Tropic.Mag.leftMark q9 q114 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q11 q27) q25) q20) q23) q24) q35 (Tropic.Mag.rootMark q9 q114)
     have q118 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q117)
     have q119 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q118)
     have q120 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q33 32 _ 41 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q119)
     have q121 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q33 q114 _ q57) _ q120
     have q123 := Tropic.Lin.rzPlus _ _ _ q72 _ (@Tropic.Lin.rzPlus q9 q33 _ q73 _ (@Tropic.Lin.radd q9 q33 q28 _ (@Tropic.spot_intro q9 q33 34 q28 41 rfl rfl) q27 _ (Tropic.spot_intro q9 q33 33 q27 41 rfl rfl) _ _
       (Tropic.spot_intro q9 q33 24 2 41 rfl rfl) (@Tropic.Op.subRow q9 _ q27)))
     have q126 := @Iff.mp _ (Tropic.Good q9 true true q28) (Tropic.Op.leSub q9 2 q27) (@Scale.two_le _)
     have q127 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q9 q33 34 q28 41 rfl rfl) q126
     have q128 := Tropic.Lin.plus q9 q33 true q16 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 25)) 2) q82 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 34))) q127
     have q130 := fun (q122 : ¬Tropic.Promo q9 true q16 q27) => have q124 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q33 33 q27 41 rfl rfl) q122 :); have q125 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q16 _ q123) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 33))) q124 :);
       (Tropic.Lin.finish q9 q33 true q16 true (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.spot_intro q9 q33 7 q16 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 41 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 25))
          (Tropic.Pack.spot (Nat.pow 41 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 34)) (Tropic.Pack.spot (Nat.pow 41 33))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 41 24)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 33)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 25)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 34)))))
          (Tropic.Lin.plus _ _ _ _ _ q125 _ q128) 1 (@Tropic.checked q9 q33 _ 41 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 q45 q16) (HB.ell_pos (Slot.I t))) :)
     have q131 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q130)
     have q132 := Tropic.spot_intro q9 q33 32 (Tropic.Step.cost q9 q27) 41 rfl rfl
     have q133 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q33 33 q27 41 rfl rfl) _ _ q132 (Tropic.Step.cost_lb q9 q27) (Tropic.Step.cmp_link _ q10 _ _ q131 q50) (Tropic.Mag.twoMark q9 q114)
     have q134 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q33 11 _ 41 rfl rfl) (@Tropic.Mag.rightMark q9 q114 _ q20 q118)
     have q135 := Tropic.Mag.plus _ _ _ _ q133 _ (Tropic.Mag.times _ _ _ _ q134 3)
     have q138 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q33 2 (Slot.t s) 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 12 q20 41 rfl rfl) q103 q106 (Tropic.Mag.twoMark q9 q114)
     have q140 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q33 7 q16 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 33 q27 41 rfl rfl) q131 q50 (Tropic.Mag.twoMark q9 q114)
     have q148 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q18 q20)) (Tropic.Op.leSub q9 q18 q20) (@And.left _ _ (@And.right _ _ (@Params.Pairing.high q5 s t p k h1)))
     have q149 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q9 q33 30 _ 41 rfl rfl) q148
     have q154 := fun (q152 : Tropic.Good q9 true true q18) => @Iff.mp (0 < q32) (¬Tropic.Good q9 true true q32) (Tropic.Op.ltNot q9 q45 q32) (HB.a_pos (Slot.I t)) (@Iff.mp _ _ (@Tropic.Step.inv_good q9 q32 q18 rfl _ _) q152)
     have q156 := fun (q146 : ¬Tropic.Cmp q9 q10 q18 q20) => have q147 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q33 12 q20 41 rfl rfl) q146 :); have q150 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 41 12))) q147 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 30))) q149 :); have q151 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q33 _ q18 _ (@Tropic.Lin.radd q9 q33 _ _
       (@Tropic.spot_intro q9 q33 30 _ 41 rfl rfl) q20 _ (Tropic.spot_intro q9 q33 12 q20 41 rfl rfl) q18 _ (Tropic.spot_intro q9 q33 9 q18 41 rfl rfl) (@Tropic.Op.subRow q9 q18 q20))) _ q150 :);
       (Tropic.Lin.finish q9 q33 true q18 true (Tropic.Pack.spot (Nat.pow 41 9)) (Tropic.spot_intro q9 q33 9 q18 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 30)) (Tropic.Pack.spot
          (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 30))))) q151 0
          (@Tropic.checked q9 q33 _ 41 rfl rfl) q154 :)
     have q157 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 9 q18 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 12 q20 41 rfl rfl) (Classical.byContradiction q156) q55 (Tropic.Mag.twoMark q9 q114)
     have q160 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Slot.t t) q20)) (Tropic.Op.leSub q9 (Slot.t t) q20) (@And.right _ _ (@And.right _ _ (@Params.Pairing.high q5 s t p k h1)))
     have q161 := Tropic.Lin.ofGood _ _ _ (Slot.t t) _ _ _ (@Tropic.spot_intro q9 q33 31 _ 41 rfl rfl) q160
     have q165 := fun (q158 : ¬Tropic.Cmp q9 q10 (Slot.t t) q20) => have q159 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q33 12 q20 41 rfl rfl) q158 :); have q162 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 41 12))) q159 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 31))) q161 :); have q163 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q33 _ _ _ (@Tropic.Lin.radd q9 q33 _ _
       (@Tropic.spot_intro q9 q33 31 _ 41 rfl rfl) q20 _ (Tropic.spot_intro q9 q33 12 q20 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 6 (Slot.t t) 41 rfl rfl) (@Tropic.Op.subRow q9 _ q20))) _ q162 :);
       (Tropic.Lin.finish q9 q33 true (Slot.t t) true (Tropic.Pack.spot (Nat.pow 41 6)) (Tropic.spot_intro q9 q33 6 (Slot.t t) 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 31))
          (Tropic.Pack.spot (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 31))))) q163 0
          (@Tropic.checked q9 q33 _ 41 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 q45 (Slot.t t)) (Slot.t_pos t)) :)
     have q166 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 6 (Slot.t t) 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 12 q20 41 rfl rfl) (Classical.byContradiction q165) q47 (Tropic.Mag.twoMark q9 q114)
     have q170 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q33 21 _ 41 rfl rfl) (@Tropic.Mag.rightMark q9 q114 _ q25 (Tropic.Mag.leftMark _ _ _ _ q118))
     have q171 := @Iff.mp _ (¬Tropic.Cmp q9 q27 q25 q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q6))
     have q172 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q33 20 q25 41 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 21 _ 41 rfl rfl) (Tropic.Step.cost_lb q9 q25) (Tropic.Step.cmp_z _ _ _ _ q171) (Tropic.Mag.twoMark q9 q114)
     have q173 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q114 _ q34) _ (Tropic.Mag.plus _ _ _ _ q170 _ q172)
     have q174 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 20 q25 41 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q6))) q15 _ q173
       (@Tropic.checked q9 q33 _ 41 rfl rfl)
     have q175 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q114 _ q34) _ (@Tropic.Mag.plus q9 q33 q114 _ (@Tropic.Mag.marked q9 q33 q114 q11 _ (@Tropic.spot_intro q9 q33 23 _ 41 rfl rfl) (@Tropic.Mag.leftMark q9 q114 q11 q27 q119)) _
       (@Tropic.Mag.weak q9 q33 q114 q10 q11 _ (Tropic.spot_intro q9 q33 22 q11 41 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 23 _ 41 rfl rfl) (@Tropic.Step.cost_lb q9 q11) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.twoMark q9 q114)))
     have q176 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 22 q11 41 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ (Settings.on_G q6)))) q15 _ q175
       (@Tropic.checked q9 q33 _ 41 rfl rfl)
     have q178 := @Iff.mp _ (¬Tropic.Cmp q9 q20 q23 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q5)))
     have q179 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q33 16 _ 41 rfl rfl) (@Tropic.Mag.rightMark q9 q114 _ q23 (Tropic.Mag.leftMark _ _ _ _ q117))
     have q180 := @Iff.mp _ (¬Tropic.Cmp q9 q35 q23 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q5)))
     have q181 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q33 15 q23 41 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 16 _ 41 rfl rfl) (Tropic.Step.cost_lb q9 q23) (Tropic.Step.cmp_z _ _ _ _ q180) (Tropic.Mag.twoMark q9 q114)
     have q182 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q114 _ q34) _ (Tropic.Mag.plus _ _ _ _ q179 _ q181)
     have q183 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 15 q23 41 rfl rfl) q178 q15 _ q182 (@Tropic.checked q9 q33 _ 41 rfl rfl)
     have q184 := @Iff.mp _ (¬Tropic.Cmp q9 q23 q24 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q5)))
     have q185 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q33 18 _ 41 rfl rfl) (@Tropic.Mag.rightMark q9 q114 _ q24 q117)
     have q186 := @Iff.mp _ (¬Tropic.Cmp q9 q35 q24 q12) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q5))
     have q187 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q33 17 q24 41 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 18 _ 41 rfl rfl) (Tropic.Step.cost_lb q9 q24) (Tropic.Step.cmp_z _ _ _ _ q186) (Tropic.Mag.twoMark q9 q114)
     have q188 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q114 _ q34) _ (Tropic.Mag.plus _ _ _ _ q185 _ q187)
     have q189 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 17 q24 41 rfl rfl) q184 q15 _ q188 (@Tropic.checked q9 q33 _ 41 rfl rfl)
     have q191 := @Iff.mp _ (¬Tropic.Cmp q9 q35 q14.bar q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q14))
     have q192 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 q33 19 _ 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 0 q12 41 rfl rfl) (@And.right _ _ (@Settings.on_r q6)) (Tropic.Step.cmp_z _ _ _ _ q191)
       (Tropic.Mag.rightMark _ _ _ _ q119)
     have q193 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 41 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 19 _ 41 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q5))) q15 _ q192
       (@Tropic.checked q9 q33 _ 41 rfl rfl)
     have q194 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q114 _ q34) _ (@Tropic.Mag.plus q9 q33 q114 _ q134 _ (@Tropic.Mag.weak q9 q33 q114 q10 q20 _ (Tropic.spot_intro q9 q33 12 q20 41 rfl rfl) _ _
       (@Tropic.spot_intro q9 q33 11 _ 41 rfl rfl) (Tropic.Step.cost_lb q9 q20) (Tropic.Step.cmp_z _ _ _ _ q62) (Tropic.Mag.twoMark q9 q114)))
     have q195 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 12 q20 41 rfl rfl) q62 q15 _ q194 (@Tropic.checked q9 q33 _ 41 rfl rfl)
     have q204 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 9 q18 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 12 q20 41 rfl rfl) (Classical.byContradiction q156) q55 (Tropic.Mag.twoMark q9 q36)
     have q205 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 6 (Slot.t t) 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 12 q20 41 rfl rfl) (Classical.byContradiction q165) q47 (Tropic.Mag.twoMark q9 q36)
     have q207 := Tropic.Lin.ofZero _ _ true q22 _ (@Tropic.Lin.rzPlus q9 q33 _ (@Tropic.Lin.radd q9 q33 q30 _ (@Tropic.spot_intro q9 q33 35 q30 41 rfl rfl) _ _ q38 q29 _ (@Tropic.spot_intro q9 q33 36 q29 41 rfl rfl)
       (@Tropic.Op.subRow q9 q29 _)) _ (@Tropic.Lin.radd q9 q33 q22 _ (Tropic.spot_intro q9 q33 14 q22 41 rfl rfl) q19 _ (Tropic.spot_intro q9 q33 10 q19 41 rfl rfl) _ _ q38 (@Tropic.Op.subRow q9 _ q19)))
     have q211 := fun (q209 : ¬Tropic.Good q9 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q9 true true (Slot.t t)) (Tropic.Op.ltNot q9 q45 (Slot.t t)) (Slot.t_pos t) (Tropic.Step.sign_cover _ _ q209)
     have q214 := fun (q212 : ¬Tropic.Good q9 true false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q9 true true q16) (Tropic.Op.ltNot q9 q45 q16) (HB.ell_pos (Slot.I t)) (Tropic.Step.sign_cover _ _ q212)
     have q215 := Tropic.Step.prod_sign q9 (Slot.t t) q16 q17 rfl false false (Classical.byContradiction q211) (Classical.byContradiction q214)
     let q216 := Tropic.Op.inv q9 q31
     have q218 := Tropic.Lin.ofZero _ _ true q31 _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 37 _ 41 rfl rfl) q32 _ (@Tropic.spot_intro q9 q33 38 q32 41 rfl rfl) q31 _
       (Tropic.spot_intro q9 q33 39 q31 41 rfl rfl) (@Tropic.Op.subRow q9 q31 q32)))
     have q221 := fun (q219 : ¬Tropic.Good q9 true false q18) => @Iff.mp (0 < q32) (¬Tropic.Good q9 true true q32) (Tropic.Op.ltNot q9 q45 q32) (HB.a_pos (Slot.I t)) (@Iff.mp _ _ (@Tropic.Step.inv_good q9 q32 q18 rfl _ _)
       (@Tropic.Step.sign_cover q9 q18 q219))
     have q222 := Iff.mp (Tropic.Step.inv_good q9 q32 q18 rfl true false) (Classical.byContradiction q221)
     have q223 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (Tropic.spot_intro q9 q33 38 q32 41 rfl rfl) q222
     have q226 := fun (q224 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q31 q32)) => Iff.mp (Tropic.Op.ltNot q9 q32 q31) (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q31 q32) (@Tropic.Step.sign_cover q9 _ q224))
     have q227 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (@Tropic.spot_intro q9 q33 37 _ 41 rfl rfl) (Classical.byContradiction q226)
     have q228 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 38)) q223 (Tropic.Pack.spot (Nat.pow 41 37)) q227
     have q230 := fun (q217 : ¬Tropic.Good q9 true false q31) => Tropic.Lin.finish q9 q33 true q31 false (Tropic.Pack.spot (Nat.pow 41 39)) (Tropic.spot_intro q9 q33 39 q31 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 37)) (Tropic.Pack.spot (Nat.pow 41 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 39))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 38)) (Tropic.Pack.spot
       (Nat.pow 41 37)))) (Tropic.Lin.plus _ _ _ _ _ q218 _ q228) 0 (@Tropic.checked q9 q33 _ 41 rfl rfl) q217
     have q231 := Iff.mpr (Tropic.Step.inv_good q9 q31 q216 rfl true false) (Classical.byContradiction q230)
     have q232 := Tropic.Step.prod_sign q9 q17 q216 q29 (Tropic.Op.divRow q9 q17 q31) false false q215 q231
     have q233 := fun (q208 : Tropic.Promo q9 false q22 q29) => Tropic.Step.promo_sign _ _ _ _ q208 q232
     have q234 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q33 36 q29 41 rfl rfl) q233
     have q235 := Tropic.Lin.plus _ _ _ _ _ q207 (Tropic.Pack.spot (Nat.pow 41 36)) q234
     have q236 := @Iff.mp _ (Tropic.Good q9 true true q30) (Tropic.Op.leSub q9 q29 (Slot.nu t)) (And.left (Slot.nu_bounds t))
     have q237 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q9 q33 35 q30 41 rfl rfl) q236
     have q250 := Tropic.checked q9 q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 41 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 2)) (Tropic.Pack.spot (Nat.pow 41 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.Pack.spot (Nat.pow 41 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 41 6)) (Tropic.Pack.spot (Nat.pow 41 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.spot (Nat.pow 41 9))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 41 10))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 11))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 41 12)))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 41 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 14))))))))) 41 rfl rfl
     have q252 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q36 _ q34) _ (@Tropic.Mag.plus q9 q33 q36 _ (@Tropic.Mag.marked q9 q33 q36 q23 _ (@Tropic.spot_intro q9 q33 16 _ 41 rfl rfl) (@Tropic.Mag.rightMark q9 q36 _ q23
       (Tropic.Mag.leftMark _ _ _ _ q59))) _ (@Tropic.Mag.weak q9 q33 q36 q10 q23 _ (Tropic.spot_intro q9 q33 15 q23 41 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 16 _ 41 rfl rfl) (Tropic.Step.cost_lb q9 q23) (Tropic.Step.cmp_z _ _ _ _ q180)
       (Tropic.Mag.twoMark q9 q36)))
     have q253 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 15 q23 41 rfl rfl) q178 q15 _ q252 (@Tropic.checked q9 q33 _ 41 rfl rfl)
     have q254 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q36 _ q34) _ (@Tropic.Mag.plus q9 q33 q36 _ (@Tropic.Mag.marked q9 q33 q36 q24 _ (@Tropic.spot_intro q9 q33 18 _ 41 rfl rfl) (@Tropic.Mag.rightMark q9 q36 _ q24 q59)) _
       (@Tropic.Mag.weak q9 q33 q36 q10 q24 _ (Tropic.spot_intro q9 q33 17 q24 41 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 18 _ 41 rfl rfl) (Tropic.Step.cost_lb q9 q24) (Tropic.Step.cmp_z _ _ _ _ q186) (Tropic.Mag.twoMark q9 q36)))
     have q255 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 17 q24 41 rfl rfl) q184 q15 _ q254 (@Tropic.checked q9 q33 _ 41 rfl rfl)
     have q257 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q9 q36 _ q25 (@Tropic.Mag.leftMark q9 q36 _ q35 (@Tropic.Mag.rootMark q9 q36)))
     have q258 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 q33 19 _ 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 0 q12 41 rfl rfl) (@And.right _ _ (@Settings.on_r q6)) (Tropic.Step.cmp_z _ _ _ _ q191) q257
     have q259 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 41 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 19 _ 41 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q5))) q15 _ q258
       (@Tropic.checked q9 q33 _ 41 rfl rfl)
     have q260 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q33 21 _ 41 rfl rfl) (@Tropic.Mag.rightMark q9 q36 _ q25 (@Tropic.Mag.leftMark q9 q36 _ q35 (@Tropic.Mag.rootMark q9 q36)))
     have q261 := Tropic.Mag.plus _ _ _ _ q260 _ (@Tropic.Mag.weak q9 q33 q36 q10 q25 _ (Tropic.spot_intro q9 q33 20 q25 41 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 21 _ 41 rfl rfl) (Tropic.Step.cost_lb q9 q25)
       (Tropic.Step.cmp_z _ _ _ _ q171) (Tropic.Mag.twoMark q9 q36))
     have q262 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q36 _ q34) _ q261
     have q263 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 20 q25 41 rfl rfl) q171 q15 _ q262 (@Tropic.checked q9 q33 _ 41 rfl rfl)
     have q265 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q36 _ q34) _ (@Tropic.Mag.plus q9 q33 q36 _ (@Tropic.Mag.marked q9 q33 q36 q11 _ (@Tropic.spot_intro q9 q33 23 _ 41 rfl rfl) (@Tropic.Mag.leftMark q9 q36 q11 q20 q60)) _
       (@Tropic.Mag.weak q9 q33 q36 q10 q11 _ (Tropic.spot_intro q9 q33 22 q11 41 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 23 _ 41 rfl rfl) (@Tropic.Step.cost_lb q9 q11) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.twoMark q9 q36)))
     have q266 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 22 q11 41 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ (Settings.on_G q6)))) q15 _ q265
       (@Tropic.checked q9 q33 _ 41 rfl rfl)
     have q268 := fun (q1 : ¬Scale.Mod ρ.L q3) => have q41 := (fun (q39 : Tropic.Good q9 false false q2) => have q40 := (Tropic.Step.prod_left q9 q2 (HPrime.log p) q3 rfl q39 :); (Tropic.Step.cmp_z q9 q11 q3 q12 q1 q40 :) :);
       have q42 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q33 2 (Slot.t s) 41 rfl rfl) _ _ q38 _ _ (Tropic.spot_intro q9 q33 4 q2 41 rfl rfl) rfl q41 :); have q43 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q36 _ q42) _
       (@Tropic.Mag.ofUnit q9 q33 q36 _ (@Tropic.Mag.ofMul q9 q33 q2 _ (Tropic.spot_intro q9 q33 4 q2 41 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 5 _ 41 rfl rfl) q3 _ (@Tropic.spot_intro q9 q33 1 q3 41 rfl rfl) rfl
       (@Tropic.Step.cmp_z q9 q11 q3 q12 q1))) :); have q65 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q37 _ q43) _ (Tropic.Mag.plus _ _ _ _ q58 _ q64) :); have q69 := (fun (q67 : Tropic.Good q9 false false (HPrime.log p)) =>
       have q68 := (Tropic.Step.prod_right q9 q2 (HPrime.log p) q3 rfl q67 :); (Tropic.Step.cmp_z q9 q11 q3 q12 q1 q68 :) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _ q66 _ _ (Tropic.spot_intro q9 q33 0 q12 41 rfl rfl)
       (@Tropic.Op.impApp _ _ (@Settings.on_p q6 p) (@Params.Pairing.has q5 s t p k h1)) q69 (@Tropic.Mag.rightMark q9 q36 _ q35 (@Tropic.Mag.rootMark q9 q36)) :); have q109 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q70 _ q94) _
       (Tropic.Mag.plus _ _ _ _ q107 _ q108) :); have q113 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q33 4 q2 41 rfl rfl) _ _ q66 _ _ (Tropic.spot_intro q9 q33 1 q3 41 rfl rfl) rfl (Tropic.Step.cmp_z q9 q11 q3 q12 q1) :);
       have q115 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q114 _ q113) _ (Tropic.Mag.ofUnit _ _ q114 _ q52) :); have q116 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q33 _ _ q42) _ q115 :);
       have q136 := (Tropic.Mag.plus _ _ _ _ q116 _ (Tropic.Mag.plus _ _ _ _ q121 _ q135) :); have q137 := (Tropic.Mag.weak _ _ _ _ _ _ q66 _ _ (Tropic.spot_intro q9 q33 0 q12 41 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q6 p)
       (@Params.Pairing.has q5 s t p k h1)) q69 (@Tropic.Mag.rightMark q9 q114 _ q35 (Tropic.Mag.rootMark q9 q114)) :); have q139 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 q33 q114 _ (@Tropic.Mag.weak q9 q33 q114 q10 q20 _
       (Tropic.spot_intro q9 q33 12 q20 41 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 11 _ 41 rfl rfl) (Tropic.Step.cost_lb q9 q20) (Tropic.Step.cmp_z _ _ _ _ q62) (Tropic.Mag.twoMark q9 q114)) 3) _ (Tropic.Mag.plus _ _ _ _ q137 _ q138) :);
       have q144 := (fun (q141 : Tropic.Good q9 false false (Slot.nu t)) => have q142 := (Tropic.Step.prod_right q9 (Slot.t s) (Slot.nu t) q2 rfl q141 :); have q143 := (Tropic.Step.prod_left q9 q2 (HPrime.log p) q3 rfl q142 :);
       (Tropic.Step.cmp_z q9 q11 q3 q12 q1 q143 :) :); have q197 := (fun (q112 : Tropic.Cmp q9 q10 (Slot.nu t) q19) => have q145 := (Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ (Tropic.spot_intro q9 q33 10 q19 41 rfl rfl) q112 q144
       (Tropic.Mag.twoMark q9 q114) :); have q167 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q140 _ q145) _ (Tropic.Mag.plus _ _ _ _ q157 _ q166) :); have q168 := (Tropic.Mag.plus _ _ _ _ q136 _
       (Tropic.Mag.plus _ _ _ _ q139 _ q167) :); have q169 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 1 q3 41 rfl rfl) q1 q15 _ q168
       (@Tropic.checked q9 q33 _ 41 rfl rfl) :); have q177 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q169 q174) q176 :); have q190 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q177 q183) q189 :);
       have q196 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q190 q193) q195 :); (Tropic.Mag.finish _ _ q196 :) :); have q198 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q33 10 q19 41 rfl rfl) q197 :);
       have q202 := (fun (q110 : ¬Tropic.Cmp q9 q10 (Slot.nu t) q22) => have q199 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q33 14 q22 41 rfl rfl) q110 :); have q200 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 41 10)) q198 (Tropic.Pack.spot (Nat.pow 41 14)) q199 :); (Tropic.Lin.finish q9 q33 false (Slot.nu t) false (Tropic.Pack.spot (Nat.pow 41 3)) q38 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.Pack.spot (Nat.pow 41 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 10)) (Tropic.Pack.spot (Nat.pow 41 14))))
       (Tropic.Lin.plus _ _ _ _ _ q111 _ q200) 0 (@Tropic.checked q9 q33 _ 41 rfl rfl) q144 :) :); have q203 := (Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ (Tropic.spot_intro q9 q33 14 q22 41 rfl rfl) (Classical.byContradiction q202) q144
       (Tropic.Mag.twoMark q9 q36) :); have q243 := (fun (q240 : Tropic.Good q9 true false q22) => have q241 := (Tropic.Step.sign_zero _ _ q240 (@Iff.mp _ _ (@Tropic.Op.leSub q9 _ q19) (@And.right _ _ (Slot.nu_bounds t))) :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q202) q144 q241 :) :); have q245 := (fun (q206 : ¬Tropic.Cmp q9 q10 q22 q19) => have q238 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q9 q33 10 q19 41 rfl rfl) q206 :); have q239 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 35))) q237 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10))) q238 :);
       (Tropic.Lin.finish q9 q33 true q22 false (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.spot_intro q9 q33 14 q22 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 41 35)) (Tropic.Pack.spot (Nat.pow 41 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 36)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.Pack.spot (Nat.pow 41 10))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 41 3))))) (Tropic.Pack.spot (Nat.pow 41 36))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10)))))
       (Tropic.Lin.plus _ _ _ _ _ q235 _ q239) 0 (@Tropic.checked q9 q33 _ 41 rfl rfl) q243 :) :); have q246 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q202) q144 :); have q247 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q9 q33 14 q22 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 10 q19 41 rfl rfl) (Classical.byContradiction q245) q246 (Tropic.Mag.twoMark q9 q36) :); have q248 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q203 _ q204) _ (Tropic.Mag.plus _ _ _ _ q205 _ q247) :); have q249 := (Tropic.Mag.plus _ _ _ _ q65 _ (Tropic.Mag.plus _ _ _ _ q109 _ q248) :); have q251 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q9 q33 0 q12 41 rfl rfl) _ _ (Tropic.spot_intro q9 q33 1 q3 41 rfl rfl) q1 q15 _ q249 q250 :); have q256 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q251 q253) q255 :);
       have q264 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q256 q259) q263 :); have q267 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q264 q266) (@Tropic.Mag.forceOut q9 q33 q36 q35 q12 _
       (Tropic.spot_intro q9 q33 0 q12 41 rfl rfl) q20 _ (Tropic.spot_intro q9 q33 12 q20 41 rfl rfl) q62 q15 _ (@Tropic.Mag.plus q9 q33 q36 _ (Tropic.Mag.ofUnit _ _ q36 _ q34) _ (@Tropic.Mag.plus q9 q33 q36 _ q61 _ q63))
       (@Tropic.checked q9 q33 _ 41 rfl rfl)) :); (Tropic.Mag.finish _ _ q267 :)
     exact Classical.byContradiction q268)
  lo_ey := by
    intro s t p k x h1 h2
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @LensPage.lo_ey _ _ (@Pages.toLensPage _ _ qi1) _ _ _ _ _ h1 h2
     exact Sends.atHigh _ q1 (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@lo z ρ o F s t p) (@ey z ρ o F s p x)) (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
       (@hi z ρ o F s t p) (@ey z ρ o F t p x))))
  ey_joint := by
    intro s t p k x h1 h2 h3
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @LensPage.ey_joint _ _ (@Pages.toLensPage _ _ qi1) _ _ _ _ _ h1 h2 h3
     have q2 := Portal.Maps.ker (@Portal.Maps.copair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@lo z ρ o F s t p) (@Portal.Maps.neg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@hi z ρ o F s t p)))
     have q3 := Portal.Maps.pair (@ey z ρ o F s p x) (@ey z ρ o F t p x)
     have q4 := Portal.Maps.range (@arc z ρ o F p x (Slot.a s) (Slot.b s))
     exact Sends.atHigh _ q1 (Rules.sub_eq (Portal.Maps.image q3 q4) q2))
  le_lo_ker := by
    intro s t p k h1
    (suffices q0 : Scale.Mod ρ.L ((Slot.t t + Slot.t s) * HPrime.log p / Slot.a t) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @LensPage.le_lo_ker _ _ (@Pages.toLensPage _ _ qi1) _ _ _ _ h1
        have q2 := Chassis.C._proof_2 z.toChassis
        have q3 := Chassis.C._proof_2 ((KitParts.out o).toChassis)
        have q4 := @Rules.sub_le _ _ _ _ _ _ _ _ _ _ (Obj.rollIm (Plates.Y z s p Mode.canon) (Scale.res z.G ((Slot.t t + Slot.t s) * HPrime.log p / Slot.a t))) _ (Obj.rollIm (Plates.Y (KitParts.out o) s p Mode.canon) (Scale.res
          (KitParts.out o).G ((Slot.t t + Slot.t s) * HPrime.log p / Slot.a t))) _ (@Portal.Gentle.roll _ _ _ _ _ _ _ _ _ _ _ _ (@gentle_Y z ρ o F s p _) _ _ _ _ (@Portal.top _ _ _ _ _ _ _ _ _ _) (@Tune.fix_res _ _ _ _ q0))
          (@Portal.Maps.ker _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@lo z ρ o F s t p))
        exact Sends.atHigh _ q1 q4))
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Slot.t t + Slot.t s
     let q3 := q2 * HPrime.log p / Slot.a t
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.two q5
     let q7 := Scale.v ρ.L
     let q8 := Tropic.Step.one q5
     have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q10 := (KitParts.out o).toParams
     have q11 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q7 q8) (Iff.refl (¬Grow 2 (Scale.v q10.G) 1)) (And.left (Settings.on_G q10.toSettings))
     let q12 := z.toSettings
     have q13 := And.right (@And.right _ _ (Settings.on_G q10.toSettings))
     have q14 := Tropic.Step.cmp_link q5 (Scale.v q12.sharp) q7 q8 q13 (Tropic.Step.cmp_z _ _ _ _ q11)
     let q16 := HB.a (Slot.I t)
     let q17 := Tropic.Op.inv q5 q16
     let q20 := Params.slotCap q10
     let q21 := Tropic.Op.sub q5 (HB.b (Slot.I t)) (2 * Slot.a t)
     let q22 := Params.floorWide q10
     let q23 := Scale.v (Params.d q10)
     let q24 := Scale.v q12.h
     let q25 := Tropic.Op.sub q5 (Slot.t s) q20
     let q26 := Tropic.Op.sub q5 (HB.b (Slot.I t)) q20
     let q27 := Tropic.Op.sub q5 (Slot.t t) q20
     let q28 : (Tropic.Basis q5) := { base := 39, env := Tropic.fork q5 13 (Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q3) fun h => q2)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h =>
                                        HPrime.log p) fun h => q2 * HPrime.log p) (Tropic.fork q5 5 (fun h => q17) fun h => Tropic.Step.cost q5 q20))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q20) (Tropic.fork q5 8 (fun h => q21)
                                        fun h => q22)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q22) fun h => q23) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 q23) fun h => q12.bar)))) (Tropic.fork q5 20
       (Tropic.fork q5 16 (Tropic.fork q5 14 (fun h => q24) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q24) fun h => q7)) (Tropic.fork q5 18 (Tropic.fork q5 17 (fun h => Tropic.Step.cost q5 q7) fun h => Tropic.Op.sub q5 q17 q20)
       (Tropic.fork q5 19 (fun h => Slot.t t) fun h => Slot.t s))) (Tropic.fork q5 23 (Tropic.fork q5 21 (fun h => q25) (Tropic.fork q5 22 (fun h => q26) fun h => HB.b (Slot.I t))) (Tropic.fork q5 25 (Tropic.fork q5 24 (fun h => q27)
       fun h => 2 * Slot.a t) (Tropic.fork q5 26 (fun h => q16) fun h => Tropic.Op.sub q5 (HB.b (Slot.I t)) q16)))) }
     have q29 := Tropic.spot_intro q5 q28 3 (HPrime.log p) 39 rfl rfl
     have q30 := Tropic.spot_intro q5 q28 4 (q2 * HPrime.log p) 39 rfl rfl
     have q31 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (q2 * HPrime.log p)
     let q33 := Scale.v q12.r
     let q34 := Scale.v q10.u
     have q37 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q7 q20) q22) q23) q33) q24) q34)
     have q38 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q37)
     have q39 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q38)
     have q40 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q39)
     have q41 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q28 6 _ 39 rfl rfl) q40
     have q42 := @Iff.mp _ (¬Tropic.Cmp q5 q34 q20 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q10)))
     have q43 := Tropic.spot_intro q5 q28 6 (Tropic.Step.cost q5 q20) 39 rfl rfl
     have q44 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q7 q20) q22) q23) q33) q24) q34)
     have q45 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q28 7 q20 39 rfl rfl) _ _ q43 (Tropic.Step.cost_lb q5 q20) (Tropic.Step.cmp_z _ _ _ _ q42) q44
     have q46 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q41 2) _ (Tropic.Mag.times _ _ _ _ q45 2)
     have q54 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q17 q20)) (Tropic.Op.leSub q5 q17 q20) (@And.left _ _ (@And.right _ _ (@Params.Pairing.high q10 s t p k h1)))
     have q55 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q5 q28 18 _ 39 rfl rfl) q54
     let q59 := Tropic.Step.zero q5
     have q61 := fun (q58 : Tropic.Good q5 true true q17) => @Iff.mp (0 < q16) (¬Tropic.Good q5 true true q16) (Tropic.Op.ltNot q5 q59 q16) (HB.a_pos (Slot.I t)) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q16 q17 rfl _ _) q58)
     have q63 := fun (q52 : ¬Tropic.Promo q5 true q17 q20) => have q53 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q28 7 q20 39 rfl rfl) q52 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 39 7))) q53 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18))) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q28 _ q17 _ (@Tropic.Lin.radd q5 q28 _ _
       (@Tropic.spot_intro q5 q28 18 _ 39 rfl rfl) q20 _ (Tropic.spot_intro q5 q28 7 q20 39 rfl rfl) q17 _ (Tropic.spot_intro q5 q28 5 q17 39 rfl rfl) (@Tropic.Op.subRow q5 q17 q20))) _ q56 :);
       (Tropic.Lin.finish q5 q28 true q17 true (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.spot_intro q5 q28 5 q17 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 18)) (Tropic.Pack.spot
          (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18))))) q57 0
          (@Tropic.checked q5 q28 _ 39 rfl rfl) q61 :)
     have q64 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q63)
     have q67 := fun (q65 : Tropic.Good q5 false false q17) => @Iff.mp (0 < q16) (¬Tropic.Good q5 true true q16) (Tropic.Op.ltNot q5 q59 q16) (HB.a_pos (Slot.I t)) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q16 q17 rfl _ _)
       (@Tropic.Step.of_zero q5 q17 _ q65))
     have q68 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q28 5 q17 39 rfl rfl) _ _ (Tropic.spot_intro q5 q28 7 q20 39 rfl rfl) q64 q67 q44
     have q70 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q28 _ (@Tropic.Lin.radd q5 q28 q25 _ (@Tropic.spot_intro q5 q28 21 q25 39 rfl rfl) q20 _ (Tropic.spot_intro q5 q28 7 q20 39 rfl rfl) _ _
       (@Tropic.spot_intro q5 q28 20 _ 39 rfl rfl) (@Tropic.Op.subRow q5 _ q20))) _ (@Tropic.Lin.rzTimes q5 q28 _ (@Tropic.Lin.radd q5 q28 q26 _ (@Tropic.spot_intro q5 q28 22 q26 39 rfl rfl) q20 _
       (Tropic.spot_intro q5 q28 7 q20 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q28 23 _ 39 rfl rfl) (@Tropic.Op.subRow q5 _ q20)) 2)
     have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q28 _ (@Tropic.Lin.radd q5 q28 _ _ (@Tropic.spot_intro q5 q28 19 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q28 20 _ 39 rfl rfl) q2 _
       (Tropic.spot_intro q5 q28 2 q2 39 rfl rfl) rfl)) _ q70
     have q72 := Tropic.spot_intro q5 q28 25 (2 * Slot.a t) 39 rfl rfl
     have q73 := Tropic.Op.scaleMul q5 2 q16 (2 * Slot.a t) 1 2 rfl (Tropic.Op.castRow q5 2)
     have q74 := Tropic.Lin.rscale _ _ _ _ q72 _ _ (Tropic.spot_intro q5 q28 26 q16 39 rfl rfl) _ _ q73
     have q75 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q5 q28 _ (@Tropic.Lin.radd q5 q28 q21 _ (Tropic.spot_intro q5 q28 8 q21 39 rfl rfl) _ _ q72 _ _ (@Tropic.spot_intro q5 q28 23 _ 39 rfl rfl) (@Tropic.Op.subRow q5 _ _))) 2
     have q76 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q74 2) _ q75
     have q77 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q28 _ (@Tropic.Lin.radd q5 q28 q27 _ (@Tropic.spot_intro q5 q28 24 q27 39 rfl rfl) q20 _ (Tropic.spot_intro q5 q28 7 q20 39 rfl rfl) _ _
       (@Tropic.spot_intro q5 q28 19 _ 39 rfl rfl) (@Tropic.Op.subRow q5 _ q20))) _ q76
     have q78 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzPlus _ _ _ q71 _ q77)
     have q84 := fun (q80 : Tropic.Good q5 false false q16) => have q81 := (Iff.mpr (Tropic.Step.inv_good q5 q16 q17 rfl false false) q80 :); have q82 := (Iff.mp (Tropic.Step.inv_good q5 q16 q17 rfl true true)
       (Tropic.Step.of_zero _ _ true q81) :); (@Iff.mp (0 < q16) (¬Tropic.Good q5 true true q16) (Tropic.Op.ltNot q5 q59 q16) (HB.a_pos (Slot.I t)) q82 :)
     have q85 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q28 26 q16 39 rfl rfl) _ _ (Tropic.spot_intro q5 q28 5 q17 39 rfl rfl) rfl q84
     have q86 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q7 q34) q20) q22) q23) q33) q24) _ (Tropic.Mag.negUnit _ _ _ q85)
     have q88 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q7 q34) q20) q22) q23) q33) q24)
     have q89 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q88)
     have q90 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q89)
     have q91 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q90)
     have q97 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q7 q34) q20) q22) q23) q33) q24)
     have q101 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q28 _ _ (@Tropic.Mag.ofOne q5 q28 _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl))) _ (@Tropic.Mag.plus q5 q28 _ _ (@Tropic.Mag.marked q5 q28 _ q20 _ q43
       (@Tropic.Mag.rightMark q5 _ _ q20 q90)) _ (@Tropic.Mag.weak q5 q28 _ q6 q20 _ (Tropic.spot_intro q5 q28 7 q20 39 rfl rfl) _ _ q43 (Tropic.Step.cost_lb q5 q20) (Tropic.Step.cmp_z _ _ _ _ q42) q97))
     have q102 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl) _ _ (Tropic.spot_intro q5 q28 7 q20 39 rfl rfl) q42 q14 _ q101 (@Tropic.checked q5 q28 _ 39 rfl rfl)
     have q103 := @Iff.mp _ (¬Tropic.Cmp q5 q20 q22 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q10)))
     have q104 := @Iff.mp _ (¬Tropic.Cmp q5 q34 q22 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q10)))
     have q105 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q28 9 q22 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q28 10 _ 39 rfl rfl) (Tropic.Step.cost_lb q5 q22) (Tropic.Step.cmp_z _ _ _ _ q104) q97
     have q106 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q28 _ q22 _ (@Tropic.spot_intro q5 q28 10 _ 39 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q22 (Tropic.Mag.leftMark _ _ _ _ q89))) _ q105
     have q107 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q28 _ _ (@Tropic.Mag.ofOne q5 q28 _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl))) _ q106
     have q108 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl) _ _ (Tropic.spot_intro q5 q28 9 q22 39 rfl rfl) q103 q14 _ q107 (@Tropic.checked q5 q28 _ 39 rfl rfl)
     have q110 := @Iff.mp _ (¬Tropic.Cmp q5 q22 q23 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q10)))
     have q111 := @Iff.mp _ (¬Tropic.Cmp q5 q34 q23 q8) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q10))
     have q112 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q28 11 q23 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q28 12 _ 39 rfl rfl) (Tropic.Step.cost_lb q5 q23) (Tropic.Step.cmp_z _ _ _ _ q111) q97
     have q113 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q28 _ q23 _ (@Tropic.spot_intro q5 q28 12 _ 39 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q23 q89)) _ q112
     have q114 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q28 _ _ (@Tropic.Mag.ofOne q5 q28 _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl))) _ q113
     have q115 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl) _ _ (Tropic.spot_intro q5 q28 11 q23 39 rfl rfl) q110 q14 _ q114 (@Tropic.checked q5 q28 _ 39 rfl rfl)
     have q116 := @Iff.mp _ (¬Tropic.Cmp q5 q34 q12.bar q8) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q12))
     have q117 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 q28 13 _ 39 rfl rfl) _ _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl) (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ q116) (@Tropic.Mag.rightMark q5 _ _ q33
       (Tropic.Mag.leftMark _ _ _ _ q88))
     have q118 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q28 13 _ 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q10))) q14 _ q117
       (@Tropic.checked q5 q28 _ 39 rfl rfl)
     have q120 := @Iff.mp _ (¬Tropic.Cmp q5 q33 q24 q8) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
     have q121 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q28 14 q24 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q28 15 _ 39 rfl rfl) (Tropic.Step.cost_lb q5 q24) (Tropic.Step.cmp_z _ _ _ _ q120) q97
     have q122 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q28 _ q24 _ (@Tropic.spot_intro q5 q28 15 _ 39 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q24 q88)) _ q121
     have q123 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q28 _ _ (@Tropic.Mag.ofOne q5 q28 _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl))) _ q122
     have q124 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl) _ _ (Tropic.spot_intro q5 q28 14 q24 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))) q14 _ q123
       (@Tropic.checked q5 q28 _ 39 rfl rfl)
     have q125 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q28 _ _ (@Tropic.Mag.ofOne q5 q28 _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl))) _ (@Tropic.Mag.plus q5 q28 _ _ (@Tropic.Mag.marked q5 q28 _ q7 _
       (@Tropic.spot_intro q5 q28 17 _ 39 rfl rfl) (@Tropic.Mag.leftMark q5 _ q7 q34 (Tropic.Mag.leftMark _ _ _ _ q90))) _ (@Tropic.Mag.weak q5 q28 _ q6 q7 _ (Tropic.spot_intro q5 q28 16 q7 39 rfl rfl) _ _
       (@Tropic.spot_intro q5 q28 17 _ 39 rfl rfl) (@Tropic.Step.cost_lb q5 q7) (Tropic.Step.cmp_z _ _ _ _ q11) q97))
     have q126 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl) _ _ (Tropic.spot_intro q5 q28 16 q7 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _
       (Settings.on_G q10.toSettings)))) q14 _ q125 (@Tropic.checked q5 q28 _ 39 rfl rfl)
     have q133 := Tropic.spot_intro q5 q28 20 (Slot.t s) 39 rfl rfl
     have q136 := fun (q134 : ¬Tropic.Good q5 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) (Tropic.Op.ltNot q5 q59 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q134)
     have q137 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ q133 (Classical.byContradiction q136)
     have q142 := @Iff.mp _ (Tropic.Good q5 true true q25) (Tropic.Op.leSub q5 (Slot.t s) q20) (@And.right _ _ (@And.right _ _ (@Params.Pairing.low q10 s t p k h1)))
     have q151 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q28 _ _ (@Tropic.Mag.ofOne q5 q28 _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl))) _ (@Tropic.Mag.plus q5 q28 _ _ (@Tropic.Mag.marked q5 q28 _ q22 _
       (@Tropic.spot_intro q5 q28 10 _ 39 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q22 q39)) _ (@Tropic.Mag.weak q5 q28 _ q6 q22 _ (Tropic.spot_intro q5 q28 9 q22 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q28 10 _ 39 rfl rfl)
       (Tropic.Step.cost_lb q5 q22) (Tropic.Step.cmp_z _ _ _ _ q104) q44))
     have q152 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl) _ _ (Tropic.spot_intro q5 q28 9 q22 39 rfl rfl) q103 q14 _ q151 (@Tropic.checked q5 q28 _ 39 rfl rfl)
     have q153 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q28 _ _ (@Tropic.Mag.ofOne q5 q28 _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl))) _ (@Tropic.Mag.plus q5 q28 _ _ (@Tropic.Mag.marked q5 q28 _ q23 _
       (@Tropic.spot_intro q5 q28 12 _ 39 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q23 (Tropic.Mag.leftMark _ _ _ _ q38))) _ (@Tropic.Mag.weak q5 q28 _ q6 q23 _ (Tropic.spot_intro q5 q28 11 q23 39 rfl rfl) _ _
       (@Tropic.spot_intro q5 q28 12 _ 39 rfl rfl) (Tropic.Step.cost_lb q5 q23) (Tropic.Step.cmp_z _ _ _ _ q111) q44))
     have q154 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl) _ _ (Tropic.spot_intro q5 q28 11 q23 39 rfl rfl) q110 q14 _ q153 (@Tropic.checked q5 q28 _ 39 rfl rfl)
     have q156 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q28 13 _ 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q10))) q14 _
       (@Tropic.Mag.weak q5 q28 _ q33 _ _ (@Tropic.spot_intro q5 q28 13 _ 39 rfl rfl) q8 _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl) (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ q116)
       (@Tropic.Mag.rightMark q5 _ _ q33 q38)) (@Tropic.checked q5 q28 _ 39 rfl rfl)
     have q157 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q28 _ _ (@Tropic.Mag.ofOne q5 q28 _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl))) _ (@Tropic.Mag.plus q5 q28 _ _ (@Tropic.Mag.marked q5 q28 _ q24 _
       (@Tropic.spot_intro q5 q28 15 _ 39 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q24 (Tropic.Mag.leftMark _ _ _ _ q37))) _ (@Tropic.Mag.weak q5 q28 _ q6 q24 _ (Tropic.spot_intro q5 q28 14 q24 39 rfl rfl) _ _
       (@Tropic.spot_intro q5 q28 15 _ 39 rfl rfl) (Tropic.Step.cost_lb q5 q24) (Tropic.Step.cmp_z _ _ _ _ q120) q44))
     have q158 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl) _ _ (Tropic.spot_intro q5 q28 14 q24 39 rfl rfl) q120 q14 _ q157 (@Tropic.checked q5 q28 _ 39 rfl rfl)
     have q160 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q28 _ _ (@Tropic.Mag.ofOne q5 q28 _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl))) _ (@Tropic.Mag.plus q5 q28 _ _ (@Tropic.Mag.marked q5 q28 _ q7 _
       (@Tropic.spot_intro q5 q28 17 _ 39 rfl rfl) (@Tropic.Mag.leftMark q5 _ q7 q20 (Tropic.Mag.leftMark _ _ _ _ q39))) _ (@Tropic.Mag.weak q5 q28 _ q6 q7 _ (Tropic.spot_intro q5 q28 16 q7 39 rfl rfl) _ _
       (@Tropic.spot_intro q5 q28 17 _ 39 rfl rfl) (@Tropic.Step.cost_lb q5 q7) (Tropic.Step.cmp_z _ _ _ _ q11) q44))
     have q161 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl) _ _ (Tropic.spot_intro q5 q28 16 q7 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _
       (Settings.on_G q10.toSettings)))) q14 _ q160 (@Tropic.checked q5 q28 _ 39 rfl rfl)
     have q162 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl) _ _ (Tropic.spot_intro q5 q28 7 q20 39 rfl rfl) q42 q14 _ (@Tropic.Mag.plus q5 q28 _ _ (@Tropic.Mag.ofUnit q5 q28 _ _ (@Tropic.Mag.ofOne q5 q28 _
       (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl))) _ (@Tropic.Mag.plus q5 q28 _ _ q41 _ q45)) (@Tropic.checked q5 q28 _ 39 rfl rfl)
     have q169 := Tropic.spot_intro q5 q28 23 (HB.b (Slot.I t)) 39 rfl rfl
     have q170 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q28 22 q26 39 rfl rfl) _ _ (Tropic.spot_intro q5 q28 7 q20 39 rfl rfl) _ _ q169 (Tropic.Op.subRow q5 (HB.b (Slot.I t)) q20)
     have q171 := Tropic.Lin.rzPlus _ _ _ q170 _ (@Tropic.Lin.rzNeg q5 q28 _ (@Tropic.Lin.radd q5 q28 _ _ (@Tropic.spot_intro q5 q28 27 _ 39 rfl rfl) q16 _ (Tropic.spot_intro q5 q28 26 q16 39 rfl rfl) _ _ q169 (@Tropic.Op.subRow q5 _ q16)))
     have q174 := fun (q172 : ¬Tropic.Good q5 true false q17) => @Iff.mp (0 < q16) (¬Tropic.Good q5 true true q16) (Tropic.Op.ltNot q5 q59 q16) (HB.a_pos (Slot.I t)) (@Iff.mp _ _ (Tropic.Step.inv_good q5 q16 q17 rfl true true)
       (@Tropic.Step.sign_cover q5 q17 q172))
     have q175 := Iff.mp (Tropic.Step.inv_good q5 q16 q17 rfl true false) (Classical.byContradiction q174)
     have q176 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q5 q28 26 q16 39 rfl rfl) q175
     have q177 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q26 _ q171) (Tropic.Pack.spot (Nat.pow 39 26)) q176
     have q181 := fun (q179 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 (HB.b (Slot.I t)) q16)) => Iff.mp (Tropic.Op.ltNot q5 q16 (HB.b (Slot.I t))) (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q16)
       (@Tropic.Step.sign_cover q5 _ q179))
     have q182 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (@Tropic.spot_intro q5 q28 27 _ 39 rfl rfl) (Classical.byContradiction q181)
     have q202 := Tropic.spot_intro q5 q28 19 (Slot.t t) 39 rfl rfl
     have q205 := fun (q203 : ¬Tropic.Good q5 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q5 true true (Slot.t t)) (Tropic.Op.ltNot q5 q59 (Slot.t t)) (Slot.t_pos t) (Tropic.Step.sign_cover _ _ q203)
     have q206 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ q202 (Classical.byContradiction q205)
     have q211 := @Iff.mp _ (Tropic.Good q5 true true q27) (Tropic.Op.leSub q5 (Slot.t t) q20) (@And.right _ _ (@And.right _ _ (@Params.Pairing.high q10 s t p k h1)))
     have q233 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q5 q28 _ (@Tropic.Lin.radd q5 q28 _ _ (@Tropic.spot_intro q5 q28 27 _ 39 rfl rfl) q16 _ (Tropic.spot_intro q5 q28 26 q16 39 rfl rfl) _ _ q169 (@Tropic.Op.subRow q5 _ q16))) 2
     have q234 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q170 _ q233) _ (@Tropic.Lin.rzPlus q5 q28 _ (@Tropic.Lin.rzNeg q5 q28 _ q74) _ (@Tropic.Lin.radd q5 q28 q21 _ (Tropic.spot_intro q5 q28 8 q21 39 rfl rfl) _ _ q72 _ _ q169
       (@Tropic.Op.subRow q5 _ _)))
     have q237 := @Iff.mp _ (Tropic.Good q5 true true q26) (Tropic.Op.leSub q5 (HB.b (Slot.I t)) q20) (@And.left _ _ (@Params.Pairing.high q10 s t p k h1))
     have q238 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q5 q28 22 q26 39 rfl rfl) q237
     have q239 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 27)) (@Tropic.Lin.ofGood q5 q28 _ q21 _ _ _ (@Tropic.spot_intro q5 q28 27 _ 39 rfl rfl) (Classical.byContradiction q181)) 2
     have q240 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 22))) q238 _ q239
     have q251 := Tropic.checked q5 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.spot
       (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 39 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))))))) 39 rfl rfl
     have q256 := fun (q1 : ¬Scale.Mod ρ.L q3) => have q19 := (fun (q15 : Tropic.Good q5 false false (q2 * HPrime.log p)) => have q18 := (Tropic.Step.prod_left q5 (q2 * HPrime.log p) q17 q3 (Tropic.Op.divRow q5
       (q2 * HPrime.log p) q16) q15 :); (Tropic.Step.cmp_z q5 q7 q3 q8 q1 q18 :) :); have q32 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q28 2 q2 39 rfl rfl) _ _ q29 _ _ q30 q31 q19 :); have q35 := (Tropic.Mag.ofUnit _ _
       (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q7 q20) q22) q23) q33) q24) q34) _ q32 :); have q36 := (Tropic.Mag.plus _ _ _ _ q35 _
       (@Tropic.Mag.ofUnit q5 q28 _ _ (@Tropic.Mag.ofMul q5 q28 _ _ q30 q17 _ (@Tropic.spot_intro q5 q28 5 q17 39 rfl rfl) q3 _ (@Tropic.spot_intro q5 q28 1 q3 39 rfl rfl) (Tropic.Op.divRow q5 (q2 * HPrime.log p) q16)
       (@Tropic.Step.cmp_z q5 q7 q3 q8 q1))) :); have q50 := (fun (q47 : Tropic.Good q5 false false (HPrime.log p)) => have q48 := (Tropic.Step.prod_right q5 q2 (HPrime.log p) (q2 * HPrime.log p) rfl q47 :);
       have q49 := (Tropic.Step.prod_left q5 (q2 * HPrime.log p) q17 q3 (Tropic.Op.divRow q5 (q2 * HPrime.log p) q16) q48 :); (Tropic.Step.cmp_z q5 q7 q3 q8 q1 q49 :) :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _ q29 _ _
       (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p _ p) (@Params.Pairing.has q10 s t p k h1)) q50 (@Tropic.Mag.rightMark q5 _ _ q34 q37) :); have q87 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q5 q28 _ _ q32) _ q86 :); have q92 := (Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p _ p) (@Params.Pairing.has q10 s t p k h1)) q50 q91 :);
       have q96 := (fun (q93 : Tropic.Good q5 false false q2) => have q94 := (Tropic.Step.prod_left q5 q2 (HPrime.log p) (q2 * HPrime.log p) rfl q93 :); have q95 := (Tropic.Step.prod_left q5 (q2 * HPrime.log p) q17 q3 (Tropic.Op.divRow q5
       (q2 * HPrime.log p) q16) q94 :); (Tropic.Step.cmp_z q5 q7 q3 q8 q1 q95 :) :); have q128 := (fun (q79 : Tropic.Cmp q5 q6 q2 q16) => have q98 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q28 2 q2 39 rfl rfl) _ _
       (Tropic.spot_intro q5 q28 26 q16 39 rfl rfl) q79 q96 q97 :); have q99 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q28 _ _ (@Tropic.Mag.ofMul q5 q28 _ _ q30 q17 _ (Tropic.spot_intro q5 q28 5 q17 39 rfl rfl) q3 _
       (Tropic.spot_intro q5 q28 1 q3 39 rfl rfl) (Tropic.Op.divRow q5 (q2 * HPrime.log p) q16) (@Tropic.Step.cmp_z q5 q7 q3 q8 q1))) _ (Tropic.Mag.plus _ _ _ _ q92 _ q98) :); have q100 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl) _ _ (Tropic.spot_intro q5 q28 1 q3 39 rfl rfl) q1 q14 _ (Tropic.Mag.plus _ _ _ _ q87 _ q99) (@Tropic.checked q5 q28 _ 39 rfl rfl) :); have q109 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q100 q102) q108 :); have q119 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q109 q115) q118 :); have q127 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q119 q124) q126 :);
       (Tropic.Mag.finish _ _ q127 :) :); have q129 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q28 26 q16 39 rfl rfl) q128 :); have q130 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 26)) q129 4 :);
       have q164 := (fun (q131 : Tropic.Cmp q5 q6 q2 q25) => have q144 := (fun (q141 : Tropic.Good q5 true false q25) => Tropic.Step.cmp_link _ _ _ _ q131 q96 (Tropic.Step.sign_zero _ _ q141 q142) :); have q146 := (fun
       (q132 : ¬Tropic.Cmp q5 q6 q25 q20) => have q138 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q28 7 q20 39 rfl rfl) q132 :); have q139 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 20)) q137
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) q138 :); have q140 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q28 _ q25 _ (@Tropic.Lin.radd q5 q28 q25 _ (Tropic.spot_intro q5 q28 21 q25 39 rfl rfl) q20 _
       (Tropic.spot_intro q5 q28 7 q20 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q28 20 _ 39 rfl rfl) (@Tropic.Op.subRow q5 _ q20))) _ q139 :); (Tropic.Lin.finish q5 q28 true q25 false (Tropic.Pack.spot (Nat.pow 39 21))
       (Tropic.spot_intro q5 q28 21 q25 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 21)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 20))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))))) q140 0 (@Tropic.checked q5 q28 _ 39 rfl rfl) q144 :) :); have q147 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q28 21 q25 39 rfl rfl) _ _ (Tropic.spot_intro q5 q28 7 q20 39 rfl rfl) (Classical.byContradiction q146) (Tropic.Step.cmp_link _ _ _ _ q131 q96) q44 :); have q148 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.plus q5 q28 _ _ q51 _ (@Tropic.Mag.weak q5 q28 _ q6 q2 _ (Tropic.spot_intro q5 q28 2 q2 39 rfl rfl) q25 _ (Tropic.spot_intro q5 q28 21 q25 39 rfl rfl) q131 q96 q44)) _ (Tropic.Mag.plus _ _ _ _ q68 _ q147) :);
       have q149 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q36 _ q46) _ q148 :); have q150 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl) _ _
       (Tropic.spot_intro q5 q28 1 q3 39 rfl rfl) q1 q14 _ q149 (@Tropic.checked q5 q28 _ 39 rfl rfl) :); have q155 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q150 q152) q154 :); have q159 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q155 q156) q158 :); have q163 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q159 q161) q162 :); (Tropic.Mag.finish _ _ q163 :) :); have q165 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q5 q28 21 q25 39 rfl rfl) q164 :); have q166 := (Tropic.Lin.plus _ _ _ _ _ q130 (Tropic.Pack.spot (Nat.pow 39 21)) q165 :); have q197 := (fun (q167 : Tropic.Cmp q5 q6 q2 q26) => have q186 := (fun
       (q184 : Tropic.Good q5 true false q26) => have q185 := (Tropic.Step.sign_zero _ _ q184 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ q20) (@And.left _ _ (@Params.Pairing.high q10 s t p k h1))) :);
       (Tropic.Step.cmp_link _ _ _ _ q167 q96 q185 :) :); have q188 := (fun (q168 : ¬Tropic.Cmp q5 q6 q26 q20) => have q178 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q28 7 q20 39 rfl rfl) q168 :);
       have q183 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) q178 (Tropic.Pack.spot (Nat.pow 39 27)) q182 :); (Tropic.Lin.finish q5 q28 true q26 false (Tropic.Pack.spot (Nat.pow 39 22))
       (Tropic.spot_intro q5 q28 22 q26 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 22)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 39 23)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 27)) (Tropic.Pack.spot (Nat.pow 39 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 23))))))
       (Tropic.Pack.spot (Nat.pow 39 26))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.spot (Nat.pow 39 27)))) (Tropic.Lin.plus _ _ _ _ _ q177 _ q183) 0
       (@Tropic.checked q5 q28 _ 39 rfl rfl) q186 :) :); have q189 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q28 22 q26 39 rfl rfl) _ _ (Tropic.spot_intro q5 q28 7 q20 39 rfl rfl) (Classical.byContradiction q188)
       (Tropic.Step.cmp_link _ _ _ _ q167 q96) q44 :); have q190 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q28 _ q6 q2 _ (Tropic.spot_intro q5 q28 2 q2 39 rfl rfl) q26 _
       (Tropic.spot_intro q5 q28 22 q26 39 rfl rfl) q167 q96 q44) _ q189 :); have q191 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q51 _ q68) _ q190 :); have q192 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q36 _ q46) _ q191 :); have q193 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl) _ _ (Tropic.spot_intro q5 q28 1 q3 39 rfl rfl) q1 q14 _ q192
       (@Tropic.checked q5 q28 _ 39 rfl rfl) :); have q194 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q193 q152) q154 :); have q195 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q194 q156) q158 :);
       have q196 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q195 q161) q162 :); (Tropic.Mag.finish _ _ q196 :) :); have q198 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q28 22 q26 39 rfl rfl) q197 :);
       have q199 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 22))) q198 2 :); have q223 := (fun (q200 : Tropic.Cmp q5 q6 q2 q27) => have q213 := (fun (q210 : Tropic.Good q5 true false q27) =>
       Tropic.Step.cmp_link _ _ _ _ q200 q96 (Tropic.Step.sign_zero _ _ q210 q211) :); have q215 := (fun (q201 : ¬Tropic.Cmp q5 q6 q27 q20) => have q207 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q5 q28 7 q20 39 rfl rfl) q201 :); have q208 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 19)) q206 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) q207 :); have q209 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q5 q28 _ q27 _ (@Tropic.Lin.radd q5 q28 q27 _ (Tropic.spot_intro q5 q28 24 q27 39 rfl rfl) q20 _ (Tropic.spot_intro q5 q28 7 q20 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q28 19 _ 39 rfl rfl)
       (@Tropic.Op.subRow q5 _ q20))) _ q208 :); (Tropic.Lin.finish q5 q28 true q27 false (Tropic.Pack.spot (Nat.pow 39 24)) (Tropic.spot_intro q5 q28 24 q27 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 39 24)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 19)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 19)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 39 7))))) q209 0 (@Tropic.checked q5 q28 _ 39 rfl rfl) q213 :) :); have q216 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q28 24 q27 39 rfl rfl) _ _ (Tropic.spot_intro q5 q28 7 q20 39 rfl rfl)
       (Classical.byContradiction q215) (Tropic.Step.cmp_link _ _ _ _ q200 q96) q44 :); have q217 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q28 _ _ q51 _ (@Tropic.Mag.weak q5 q28 _ q6 q2 _
       (Tropic.spot_intro q5 q28 2 q2 39 rfl rfl) q27 _ (Tropic.spot_intro q5 q28 24 q27 39 rfl rfl) q200 q96 q44)) _ (Tropic.Mag.plus _ _ _ _ q68 _ q216) :); have q218 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q36 _ q46) _ q217 :); have q219 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl) _ _ (Tropic.spot_intro q5 q28 1 q3 39 rfl rfl) q1 q14 _ q218
       (@Tropic.checked q5 q28 _ 39 rfl rfl) :); have q220 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q219 q152) q154 :); have q221 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q220 q156) q158 :);
       have q222 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q221 q161) q162 :); (Tropic.Mag.finish _ _ q222 :) :); have q224 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q28 24 q27 39 rfl rfl) q223 :);
       have q230 := (fun (q69 : ¬Tropic.Cmp q5 q6 q2 q21) => have q225 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q28 8 q21 39 rfl rfl) q69 :); have q226 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 39 8)) q225 2 :); have q227 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 24)) q224 _ q226 :); have q228 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q78 _ q166) _
       (Tropic.Lin.plus _ _ _ _ _ q199 _ q227) :); (Tropic.Lin.finish q5 q28 false q2 false (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.spot_intro q5 q28 2 q2 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 19)) (Tropic.Pack.spot (Nat.pow 39 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 21)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 20))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 22))
       (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 23)))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 24)) (Tropic.Pack.spot
       (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 19))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 25)) 1) (Tropic.Pack.swap (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 39 26)) 2))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.Pack.spot (Nat.pow 39 25))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 39 23))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 26)) 4) (Tropic.Pack.spot (Nat.pow 39 21)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 22))) 2)
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 24)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 8)) 2)))) q228 0 (@Tropic.checked q5 q28 _ 39 rfl rfl) q96 :) :); have q231 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q28 2 q2 39 rfl rfl) _ _ (Tropic.spot_intro q5 q28 8 q21 39 rfl rfl) (Classical.byContradiction q230) q96 q44 :); have q244 := (fun (q241 : Tropic.Good q5 true false q21) =>
       have q242 := (Tropic.Step.sign_zero _ _ q241 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ _) (@Params.b_le t)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q230) q96 q242 :) :); have q246 := (fun
       (q232 : ¬Tropic.Cmp q5 q6 q21 q20) => have q235 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q28 7 q20 39 rfl rfl) q232 :); have q236 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q234)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) q235 :); (Tropic.Lin.finish q5 q28 true q21 false (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.spot_intro q5 q28 8 q21 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 22)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 23)))) (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 27)) (Tropic.Pack.spot (Nat.pow 39 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 23))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 25)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 26)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.Pack.spot
       (Nat.pow 39 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 23)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 22))) (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 39 27)) 2))) (Tropic.Lin.plus _ _ _ _ _ q236 _ q240) 0 (@Tropic.checked q5 q28 _ 39 rfl rfl) q244 :) :); have q247 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q230) q96 :);
       have q248 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q28 8 q21 39 rfl rfl) _ _ (Tropic.spot_intro q5 q28 7 q20 39 rfl rfl) (Classical.byContradiction q246) q247 q44 :); have q249 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q51 _ q68) _ (Tropic.Mag.plus _ _ _ _ q231 _ q248) :); have q250 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q36 _ q46) _ q249 :); have q252 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q5 q28 0 q8 39 rfl rfl) _ _ (Tropic.spot_intro q5 q28 1 q3 39 rfl rfl) q1 q14 _ q250 q251 :); have q253 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q252 q152) q154 :);
       have q254 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q253 q156) q158 :); have q255 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q254 q161) q162 :); (Tropic.Mag.finish _ _ q255 :)
     exact Classical.byContradiction q256)
  lo_ker_le := by
    intro s t p k h1
    (suffices q0 : Scale.Mod ρ.L ((Slot.t t - Slot.t s) * HPrime.log p / Slot.b t) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @LensPage.lo_ker_le _ _ (@Pages.toLensPage _ _ qi1) _ _ _ _ h1
        have q2 := Chassis.C._proof_2 z.toChassis
        have q3 := Chassis.C._proof_2 ((KitParts.out o).toChassis)
        have q4 := @Rules.sub_le _ _ _ _ _ _ _ _ _ _ _ (Obj.rollIm (Plates.Y z s p Mode.canon) (Scale.res z.G ((Slot.t t - Slot.t s) * HPrime.log p / Slot.b t))) _ (Obj.rollIm (Plates.Y (KitParts.out o) s p Mode.canon) (Scale.res
          (KitParts.out o).G ((Slot.t t - Slot.t s) * HPrime.log p / Slot.b t))) (@Portal.Maps.ker _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@lo z ρ o F s t p)) (@Portal.Gentle.roll _ _ _ _ _ _ _ _ _ _ _ _ (@gentle_Y z ρ o F s p _) _ _ _ _
          (@Portal.top _ _ _ _ _ _ _ _ _ _) (@Tune.fix_res _ _ _ _ q0))
        exact Sends.atHigh _ q1 q4))
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Slot.t t - Slot.t s
     let q3 := q2 * HPrime.log p
     let q4 := q3 / Slot.b t
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := HB.b (Slot.I t)
     let q8 := HB.a (Slot.I t)
     let q9 := Tropic.Op.sub q6 q7 q8
     have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q11 := 2 * Slot.a t
     let q12 := Tropic.Op.sub q6 q7 q11
     let q13 := (KitParts.out o).toParams
     let q14 := Params.slotCap q13
     let q15 := Tropic.Op.sub q6 (Slot.t t) q14
     let q16 := Tropic.Op.sub q6 (Slot.t s) q14
     let q17 := (Slot.a t)⁻¹
     let q18 := Tropic.Step.one q6
     let q19 := Tropic.Op.inv q6 q7
     let q20 := Params.floorWide q13
     let q21 := Scale.v (Params.d q13)
     let q22 := z.toSettings
     let q23 := Scale.v q22.h
     let q24 := Scale.v ρ.L
     let q25 : (Tropic.Basis q6) := { base := 31, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q9) (Tropic.fork q6 1 (fun h => q8) fun h => q7)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q11)
                                        fun h => q12) (Tropic.fork q6 5 (fun h => q15) fun h => q14))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Slot.t t) (Tropic.fork q6 8 (fun h => q2) fun h => Slot.t s)) (Tropic.fork q6 11
                                        (Tropic.fork q6 10 (fun h => q16) fun h => Tropic.Op.sub q6 q17 q14) (Tropic.fork q6 12 (fun h => q17) fun h => q18)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q4)
       (Tropic.fork q6 15 (fun h => HPrime.log p) fun h => q3)) (Tropic.fork q6 18 (Tropic.fork q6 17 (fun h => q19) fun h => Tropic.Step.cost q6 q14) (Tropic.fork q6 19 (fun h => q20) fun h => Tropic.Step.cost q6 q20))) (Tropic.fork q6 23
       (Tropic.fork q6 21 (fun h => q21) (Tropic.fork q6 22 (fun h => Tropic.Step.cost q6 q21) fun h => q22.bar)) (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q23) fun h => Tropic.Step.cost q6 q23) (Tropic.fork q6 26 (fun h => q24)
       fun h => Tropic.Step.cost q6 q24)))) }
     have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q25 0 q9 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 1 q8 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 2 q7 31 rfl rfl) (Tropic.Op.subRow q6 q7 q8)
     have q27 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q26) 2
     have q28 := Tropic.Op.scaleMul q6 2 q8 q11 1 2 rfl (Tropic.Op.castRow q6 2)
     have q29 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q25 3 q11 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 1 q8 31 rfl rfl) _ _ q28
     have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q25 4 q12 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 3 q11 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 2 q7 31 rfl rfl) (Tropic.Op.subRow q6 q7 q11)
     have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q29) _ q30
     have q32 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q31)
     let q34 := q13.toSettings
     have q35 := @And.left (Much 2 1 (Scale.v q34.G)) (q34.h < q34.G ∧ q34.G ≤ q34.sharp) (Settings.on_G q34)
     let q36 := Tropic.Step.two q6
     have q37 := @Iff.mp _ (¬Tropic.Cmp q6 q36 q24 q18) (Iff.refl (¬Grow 2 (Scale.v q34.G) 1)) q35
     have q38 := Tropic.Step.cmp_link q6 (Scale.v q22.sharp) q24 q18 (And.right (@And.right _ _ (Settings.on_G q34))) (Tropic.Step.cmp_z _ _ _ _ q37)
     have q39 := Tropic.spot_intro q6 q25 15 (HPrime.log p) 31 rfl rfl
     let q44 := Scale.v q22.r
     let q45 := Scale.v q34.u
     let q46 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q24 q14) q20) q21) q44) q23) q45
     let q56 := Tropic.Step.zero q6
     have q60 := fun (q55 : Tropic.Good q6 false false q8) => have q57 := (Iff.mpr (Tropic.Step.inv_good q6 q8 q17 rfl false false) q55 :); have q58 := (Iff.mp (Tropic.Step.inv_good q6 q8 q17 rfl true true)
       (Tropic.Step.of_zero q6 q17 true q57) :); (@Iff.mp (0 < q8) (¬Tropic.Good q6 true true q8) (Tropic.Op.ltNot q6 q56 q8) (HB.a_pos (Slot.I t)) q58 :)
     have q61 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q25 1 q8 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 12 q17 31 rfl rfl) rfl q60
     have q62 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q46 _ q23 (@Tropic.Mag.leftMark q6 q46 _ q45 (@Tropic.Mag.rootMark q6 q46)))
     have q63 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q62)
     have q64 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q25 18 _ 31 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q63)
     have q65 := @Iff.mp _ (¬Tropic.Cmp q6 q45 q14 q18) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q13)))
     have q66 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q6 q25 6 q14 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q25 18 _ 31 rfl rfl) (Tropic.Step.cost_lb q6 q14) (Tropic.Step.cmp_z _ _ _ _ q65) (Tropic.Mag.twoMark q6 q46)
     have q67 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q64 2) _ (Tropic.Mag.times _ _ _ _ q66 2)
     have q68 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q46 _ q61) _ q67
     have q75 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q25 8 q2 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 9 (Slot.t s) 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 7 (Slot.t t) 31 rfl rfl) (Tropic.Op.subRow q6 (Slot.t t) (Slot.t s))
     have q76 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q25 10 q16 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 6 q14 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 9 (Slot.t s) 31 rfl rfl) (Tropic.Op.subRow q6 (Slot.t s) q14)
     have q77 := Tropic.Lin.rzPlus _ _ _ q76 _ (@Tropic.Lin.rzNeg q6 q25 _ (@Tropic.Lin.radd q6 q25 q15 _ (Tropic.spot_intro q6 q25 5 q15 31 rfl rfl) q14 _ (Tropic.spot_intro q6 q25 6 q14 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 7
       (Slot.t t) 31 rfl rfl) (@Tropic.Op.subRow q6 _ q14)))
     have q78 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzPlus _ _ _ q75 _ q77)
     have q87 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q46 _ q61) _ (Tropic.Mag.times _ _ _ _ q64 2)
     have q94 := fun (q92 : ¬Tropic.Good q6 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q56 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q92)
     have q95 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q6 q25 9 (Slot.t s) 31 rfl rfl) (Classical.byContradiction q94)
     have q100 := @Iff.mp _ (Tropic.Good q6 true true q16) (Tropic.Op.leSub q6 (Slot.t s) q14) (@And.right _ _ (@And.right _ _ (@Params.Pairing.low q13 s t p k h1)))
     have q109 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q17 q14)) (Tropic.Op.leSub q6 q17 q14) (@And.left _ _ (@And.right _ _ (@Params.Pairing.high q13 s t p k h1)))
     have q110 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q6 q25 11 _ 31 rfl rfl) q109
     have q115 := fun (q113 : Tropic.Good q6 true true q17) => @Iff.mp (0 < q8) (¬Tropic.Good q6 true true q8) (Tropic.Op.ltNot q6 q56 q8) (HB.a_pos (Slot.I t)) (@Iff.mp _ _ (Tropic.Step.inv_good q6 q8 q17 rfl true true) q113)
     have q117 := fun (q107 : ¬Tropic.Cmp q6 q36 q17 q14) => have q108 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q25 6 q14 31 rfl rfl) q107 :); have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 6))) q108 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))) q110 :); have q112 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q25 _ q17 _ (@Tropic.Lin.radd q6 q25 _ _
       (@Tropic.spot_intro q6 q25 11 _ 31 rfl rfl) q14 _ (Tropic.spot_intro q6 q25 6 q14 31 rfl rfl) q17 _ (Tropic.spot_intro q6 q25 12 q17 31 rfl rfl) (@Tropic.Op.subRow q6 q17 q14))) _ q111 :);
       (Tropic.Lin.finish q6 q25 true q17 true (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.spot_intro q6 q25 12 q17 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot
          (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))) q112 0
          (@Tropic.checked q6 q25 _ 31 rfl rfl) q115 :)
     have q120 := fun (q118 : Tropic.Good q6 false false q17) => @Iff.mp (0 < q8) (¬Tropic.Good q6 true true q8) (Tropic.Op.ltNot q6 q56 q8) (HB.a_pos (Slot.I t)) (@Iff.mp _ _ (Tropic.Step.inv_good q6 q8 q17 rfl true true)
       (@Tropic.Step.of_zero q6 q17 _ q118))
     have q121 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q25 12 q17 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 6 q14 31 rfl rfl) (Classical.byContradiction q117) q120 (Tropic.Mag.twoMark q6 q46)
     have q125 := @Iff.mp _ (¬Tropic.Cmp q6 q14 q20 q18) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q13)))
     have q126 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q25 13 q18 31 rfl rfl)
     have q127 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q25 20 _ 31 rfl rfl) (@Tropic.Mag.rightMark q6 q46 _ q20 (Tropic.Mag.leftMark _ _ _ _ q62))
     have q128 := @Iff.mp _ (¬Tropic.Cmp q6 q45 q20 q18) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q13)))
     have q129 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q6 q25 19 q20 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q25 20 _ 31 rfl rfl) (Tropic.Step.cost_lb q6 q20) (Tropic.Step.cmp_z _ _ _ _ q128) (Tropic.Mag.twoMark q6 q46)
     have q130 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q46 _ q126) _ (Tropic.Mag.plus _ _ _ _ q127 _ q129)
     have q131 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 13 q18 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 19 q20 31 rfl rfl) q125 q38 _ q130 (@Tropic.checked q6 q25 _ 31 rfl rfl)
     have q132 := @Iff.mp _ (¬Tropic.Cmp q6 q20 q21 q18) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q13)))
     have q133 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q25 22 _ 31 rfl rfl) (@Tropic.Mag.rightMark q6 q46 _ q21 q62)
     have q134 := @Iff.mp _ (¬Tropic.Cmp q6 q45 q21 q18) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q13))
     have q135 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q6 q25 21 q21 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q25 22 _ 31 rfl rfl) (Tropic.Step.cost_lb q6 q21) (Tropic.Step.cmp_z _ _ _ _ q134) (Tropic.Mag.twoMark q6 q46)
     have q136 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q46 _ q126) _ (Tropic.Mag.plus _ _ _ _ q133 _ q135)
     have q137 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 13 q18 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 21 q21 31 rfl rfl) q132 q38 _ q136 (@Tropic.checked q6 q25 _ 31 rfl rfl)
     have q139 := @Iff.mp _ (¬Tropic.Cmp q6 q45 q22.bar q18) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q22))
     have q140 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q46 _ q23 (@Tropic.Mag.leftMark q6 q46 _ q45 (@Tropic.Mag.rootMark q6 q46)))
     have q141 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 q25 23 _ 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 13 q18 31 rfl rfl) (@And.right _ _ (@Settings.on_r q34)) (Tropic.Step.cmp_z _ _ _ _ q139) q140
     have q142 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 13 q18 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q25 23 _ 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q13))) q38 _ q141
       (@Tropic.checked q6 q25 _ 31 rfl rfl)
     have q143 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q25 25 _ 31 rfl rfl) (@Tropic.Mag.rightMark q6 q46 _ q23 (@Tropic.Mag.leftMark q6 q46 _ q45 (@Tropic.Mag.rootMark q6 q46)))
     have q144 := @Iff.mp _ (¬Tropic.Cmp q6 q44 q23 q18) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q34))
     have q145 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q6 q25 24 q23 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q25 25 _ 31 rfl rfl) (Tropic.Step.cost_lb q6 q23) (Tropic.Step.cmp_z _ _ _ _ q144) (Tropic.Mag.twoMark q6 q46)
     have q146 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q46 _ q126) _ (Tropic.Mag.plus _ _ _ _ q143 _ q145)
     have q147 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 13 q18 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 24 q23 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q34))) q38 _ q146
       (@Tropic.checked q6 q25 _ 31 rfl rfl)
     have q149 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q46 _ q126) _ (@Tropic.Mag.plus q6 q25 q46 _ (@Tropic.Mag.marked q6 q25 q46 q24 _ (@Tropic.spot_intro q6 q25 27 _ 31 rfl rfl) (@Tropic.Mag.leftMark q6 q46 q24 q14 q63)) _
       (@Tropic.Mag.weak q6 q25 q46 q36 q24 _ (Tropic.spot_intro q6 q25 26 q24 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q25 27 _ 31 rfl rfl) (@Tropic.Step.cost_lb q6 q24) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.twoMark q6 q46)))
     have q150 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 13 q18 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 26 q24 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ (Settings.on_G q34)))) q38 _ q149
       (@Tropic.checked q6 q25 _ 31 rfl rfl)
     have q165 := fun (q163 : ¬Tropic.Good q6 true false q9) => Iff.mp (Tropic.Op.ltNot q6 q8 q7) (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q7 q8) (@Tropic.Step.sign_cover q6 q9 q163))
     have q166 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q25 0 q9 31 rfl rfl) (Classical.byContradiction q165)
     have q167 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 0)) q166 2
     have q193 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q6 q25 _ q26 _ (@Tropic.Lin.rzPlus q6 q25 _ q29 _ (@Tropic.Lin.rzNeg q6 q25 _ q30)))
     have q198 := fun (q195 : Tropic.Good q6 false false q9) => have q196 := (@Iff.mpr _ (Tropic.Good q6 true true q9) (Tropic.Op.leSub q6 q7 q8) (Tropic.Step.of_zero _ _ true q195) :);
       (Iff.mp (Tropic.Op.ltNot q6 q8 q7) (HB.lt (Slot.I t)) q196 :)
     have q203 := fun (q201 : ¬Tropic.Good q6 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q6 true true (Slot.t t)) (Tropic.Op.ltNot q6 q56 (Slot.t t)) (Slot.t_pos t) (Tropic.Step.sign_cover _ _ q201)
     have q204 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q6 q25 7 (Slot.t t) 31 rfl rfl) (Classical.byContradiction q203)
     have q209 := @Iff.mp _ (Tropic.Good q6 true true q15) (Tropic.Op.leSub q6 (Slot.t t) q14) (@And.right _ _ (@And.right _ _ (@Params.Pairing.high q13 s t p k h1)))
     have q251 := @Iff.mp _ (Tropic.Good q6 true true q12) (Tropic.Op.leSub q6 q7 q11) (Params.b_le t)
     have q252 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q6 q25 4 q12 31 rfl rfl) q251
     have q256 := fun (q254 : Tropic.Good q6 true true q9) => Iff.mp (Tropic.Op.ltNot q6 q8 q7) (HB.lt (Slot.I t)) (@Iff.mpr _ _ (Tropic.Op.leSub q6 q7 q8) q254)
     have q258 := fun (q1 : ¬Scale.Mod ρ.L q4) => have q42 := (fun (q40 : Tropic.Good q6 false false q3) => have q41 := (Tropic.Step.prod_left q6 q3 q19 q4 (Tropic.Op.divRow q6 q3 q7) q40 :); (Tropic.Step.cmp_z q6 q24 q4 q18 q1 q41 :) :);
       have q43 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q25 8 q2 31 rfl rfl) _ _ q39 _ _ (Tropic.spot_intro q6 q25 16 q3 31 rfl rfl) rfl q42 :); have q50 := (fun (q47 : Tropic.Good q6 false false q7) => have q48 := (Iff.mpr
       (Tropic.Step.inv_good q6 q7 q19 rfl false false) q47 :); have q49 := (Tropic.Step.prod_right _ q3 _ q4 (Tropic.Op.divRow q6 q3 q7) q48 :); (Tropic.Step.cmp_z q6 q24 q4 q18 q1 q49 :) :); have q51 := (Tropic.Mag.ofInv _ _ _ _
       (Tropic.spot_intro q6 q25 2 q7 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 17 q19 31 rfl rfl) rfl q50 :); have q52 := (Tropic.Mag.ofUnit _ _ q46 _ (Tropic.Mag.negUnit _ _ _ q51) :); have q53 := (Tropic.Mag.plus _ _ _ _ q52 _
       (@Tropic.Mag.ofUnit q6 q25 q46 _ (@Tropic.Mag.ofMul q6 q25 q3 _ (Tropic.spot_intro q6 q25 16 q3 31 rfl rfl) q19 _ (Tropic.spot_intro q6 q25 17 q19 31 rfl rfl) q4 _ (Tropic.spot_intro q6 q25 14 q4 31 rfl rfl)
       (Tropic.Op.divRow q6 q3 q7) (@Tropic.Step.cmp_z q6 q24 q4 q18 q1))) :); have q54 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q46 _ q43) _ q53 :); have q72 := (fun (q69 : Tropic.Good q6 false false (HPrime.log p)) =>
       have q70 := (Tropic.Step.prod_right q6 q2 (HPrime.log p) q3 rfl q69 :); have q71 := (Tropic.Step.prod_left q6 q3 q19 q4 (Tropic.Op.divRow q6 q3 q7) q70 :); (Tropic.Step.cmp_z q6 q24 q4 q18 q1 q71 :) :);
       have q73 := (Tropic.Mag.weak _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q6 q25 13 q18 31 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q34 p) (@Params.Pairing.has q13 s t p k h1)) q72 (@Tropic.Mag.rightMark q6 q46 _ q45
       (@Tropic.Mag.rootMark q6 q46)) :); have q83 := (fun (q80 : Tropic.Good q6 false false q2) => have q81 := (Tropic.Step.prod_left q6 q2 (HPrime.log p) q3 rfl q80 :); have q82 := (Tropic.Step.prod_left q6 q3 q19 q4
       (Tropic.Op.divRow q6 q3 q7) q81 :); (Tropic.Step.cmp_z q6 q24 q4 q18 q1 q82 :) :); have q88 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q25 q46 _ (@Tropic.Mag.ofMul q6 q25 q3 _ (Tropic.spot_intro q6 q25 16 q3 31 rfl rfl) q19 _
       (Tropic.spot_intro q6 q25 17 q19 31 rfl rfl) q4 _ (Tropic.spot_intro q6 q25 14 q4 31 rfl rfl) (Tropic.Op.divRow q6 q3 q7) (@Tropic.Step.cmp_z q6 q24 q4 q18 q1))) _ q87 :); have q89 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.plus q6 q25 q46 _ (Tropic.Mag.ofUnit _ _ q46 _ q43) _ q52) _ q88 :); have q185 := (fun (q79 : Tropic.Cmp q6 q36 q2 q16) => have q84 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q25 8 q2 31 rfl rfl) _ _
       (Tropic.spot_intro q6 q25 10 q16 31 rfl rfl) q79 q83 (Tropic.Mag.twoMark q6 q46) :); have q102 := (fun (q99 : Tropic.Good q6 true false q16) => Tropic.Step.cmp_link _ _ _ _ q79 q83 (Tropic.Step.sign_zero _ _ q99 q100) :);
       have q104 := (fun (q91 : ¬Tropic.Promo q6 true q16 q14) => have q96 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q25 6 q14 31 rfl rfl) q91 :); have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 9)) q95
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) q96 :); have q98 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q25 _ q16 _ q76) _ q97 :); (Tropic.Lin.finish q6 q25 true q16 false (Tropic.Pack.spot (Nat.pow 31 10))
       (Tropic.spot_intro q6 q25 10 q16 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) q98 0 (@Tropic.checked q6 q25 _ 31 rfl rfl) q102 :) :); have q105 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q104) :); have q106 := (Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q6 q25 10 q16 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 6 q14 31 rfl rfl) q105 (Tropic.Step.cmp_link _ _ _ _ q79 q83)
       (Tropic.Mag.twoMark q6 q46) :); have q152 := (fun (q86 : Tropic.Promo q6 true q8 q7) => have q90 := (Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q6 q25 1 q8 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 2 q7 31 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ q86) q60 (Tropic.Mag.twoMark q6 q46) :); have q122 := (Tropic.Mag.plus _ _ _ _ q90 _ (Tropic.Mag.plus _ _ _ _ q106 _ q121) :); have q123 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q25 q46 _
       (Tropic.Mag.times _ _ _ _ q66 2) _ (@Tropic.Mag.plus q6 q25 q46 _ q73 _ q84)) _ q122 :); have q124 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 13 q18 31 rfl rfl) _ _
       (Tropic.spot_intro q6 q25 14 q4 31 rfl rfl) q1 q38 _ (Tropic.Mag.plus _ _ _ _ q89 _ q123) (@Tropic.checked q6 q25 _ 31 rfl rfl) :); have q138 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q124 q131) q137 :);
       have q148 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q138 q142) q147 :); have q151 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q148 q150) (@Tropic.Mag.forceOut q6 q25 q46 q45 q18 _
       (Tropic.spot_intro q6 q25 13 q18 31 rfl rfl) q14 _ (Tropic.spot_intro q6 q25 6 q14 31 rfl rfl) q65 q38 _ (@Tropic.Mag.plus q6 q25 q46 _ (Tropic.Mag.ofUnit _ _ q46 _ q126) _ (@Tropic.Mag.plus q6 q25 q46 _ q64 _ q66))
       (@Tropic.checked q6 q25 _ 31 rfl rfl)) :); (Tropic.Mag.finish _ _ q151 :) :); have q153 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q25 2 q7 31 rfl rfl) q152 :); have q158 := (fun (q85 : ¬Tropic.Cmp q6 q36 q8 q12) =>
       have q154 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q25 4 q12 31 rfl rfl) q85 :); have q155 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) q153 (Tropic.Pack.spot
       (Nat.pow 31 4)) q154 :); have q156 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q25 _ q8 _ (@Tropic.Lin.rzPlus q6 q25 _ q29 _ (@Tropic.Lin.rzNeg q6 q25 _ q30))) _ q155 :); (Tropic.Lin.finish q6 q25 true q8 true
       (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.spot_intro q6 q25 1 q8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 31 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.spot (Nat.pow 31 4)))) q156 1 (@Tropic.checked q6 q25 _ 31 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q56 q8) (HB.a_pos (Slot.I t))) :) :);
       have q159 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q25 1 q8 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 4 q12 31 rfl rfl) (Classical.byContradiction q158) q60 (Tropic.Mag.twoMark q6 q46) :);
       have q160 := (Tropic.Mag.plus _ _ _ _ q73 _ (Tropic.Mag.plus _ _ _ _ q84 _ q159) :); have q173 := (fun (q170 : Tropic.Good q6 true false q12) => have q171 := (Tropic.Step.sign_zero _ _ q170 (@Iff.mp _ _ (@Tropic.Op.leSub q6 q7 q11)
       (@Params.b_le t)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q158) q60 q171 :) :); have q175 := (fun (q161 : ¬Tropic.Promo q6 true q12 q7) => have q162 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q6 q25 2 q7 31 rfl rfl) q161 :); have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) q162 _ q167 :); have q169 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q25 _ q12 _
       (Tropic.Lin.rzPlus _ _ _ q27 _ q31)) _ q168 :); (Tropic.Lin.finish q6 q25 true q12 false (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro q6 q25 4 q12 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4))
       (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 0)) 2))) q169 0
       (@Tropic.checked q6 q25 _ 31 rfl rfl) q173 :) :); have q176 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q175) :); have q177 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q158) q60 :);
       have q178 := (Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q6 q25 4 q12 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 2 q7 31 rfl rfl) q176 q177 (Tropic.Mag.twoMark q6 q46) :); have q179 := (Tropic.Mag.plus _ _ _ _ q106 _
       (Tropic.Mag.plus _ _ _ _ q121 _ q178) :); have q180 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q54 _ q68) _ (Tropic.Mag.plus _ _ _ _ q160 _ q179) :); have q181 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q6 q25 13 q18 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 14 q4 31 rfl rfl) q1 q38 _ q180 (@Tropic.checked q6 q25 _ 31 rfl rfl) :); have q182 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q181 q131) q137 :); have q183 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q182 q142) q147 :); have q184 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q183 q150)
       (@Tropic.Mag.forceOut q6 q25 q46 q45 q18 _ (Tropic.spot_intro q6 q25 13 q18 31 rfl rfl) q14 _ (Tropic.spot_intro q6 q25 6 q14 31 rfl rfl) q65 q38 _ (@Tropic.Mag.plus q6 q25 q46 _ (Tropic.Mag.ofUnit _ _ q46 _ q126) _
       (@Tropic.Mag.plus q6 q25 q46 _ q64 _ q66)) (@Tropic.checked q6 q25 _ 31 rfl rfl)) :); (Tropic.Mag.finish _ _ q184 :) :); have q186 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q25 10 q16 31 rfl rfl) q185 :);
       have q190 := (fun (q74 : ¬Tropic.Cmp q6 q36 q2 q15) => have q187 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q25 5 q15 31 rfl rfl) q74 :); have q188 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 10))) q186 (Tropic.Pack.spot (Nat.pow 31 5)) q187 :); (Tropic.Lin.finish q6 q25 false q2 false (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.spot_intro q6 q25 8 q2 31 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot
       (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q188) 0
       (@Tropic.checked q6 q25 _ 31 rfl rfl) q83 :) :); have q191 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q25 8 q2 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 5 q15 31 rfl rfl) (Classical.byContradiction q190) q83
       (Tropic.Mag.twoMark q6 q46) :); have q211 := (fun (q208 : Tropic.Good q6 true false q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q190) q83 (Tropic.Step.sign_zero _ _ q208 q209) :); have q213 := (fun
       (q200 : ¬Tropic.Promo q6 true q15 q14) => have q205 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q25 6 q14 31 rfl rfl) q200 :); have q206 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 7)) q204
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) q205 :); have q207 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q25 _ q15 _ (@Tropic.Lin.radd q6 q25 q15 _ (Tropic.spot_intro q6 q25 5 q15 31 rfl rfl) q14 _
       (Tropic.spot_intro q6 q25 6 q14 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 7 (Slot.t t) 31 rfl rfl) (@Tropic.Op.subRow q6 _ q14))) _ q206 :); (Tropic.Lin.finish q6 q25 true q15 false (Tropic.Pack.spot (Nat.pow 31 5))
       (Tropic.spot_intro q6 q25 5 q15 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) q207 0 (@Tropic.checked q6 q25 _ 31 rfl rfl) q211 :) :); have q214 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q213) :); have q215 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q190) q83 :); have q216 := (Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q6 q25 5 q15 31 rfl rfl) _ _
       (Tropic.spot_intro q6 q25 6 q14 31 rfl rfl) q214 q215 (Tropic.Mag.twoMark q6 q46) :); have q249 := (fun (q33 : Tropic.Promo q6 true q9 q7) => have q199 := (Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q6 q25 0 q9 31 rfl rfl) _ _
       (Tropic.spot_intro q6 q25 2 q7 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q33) q198 (Tropic.Mag.twoMark q6 q46) :); have q225 := (fun (q194 : Tropic.Cmp q6 q36 q8 q9) => have q217 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q6 q25 1 q8 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 0 q9 31 rfl rfl) q194 q60 (Tropic.Mag.twoMark q6 q46) :); have q218 := (Tropic.Mag.plus _ _ _ _ q199 _ (Tropic.Mag.plus _ _ _ _ q216 _ q217) :);
       have q219 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q25 q46 _ q73 _ (@Tropic.Mag.plus q6 q25 q46 _ q191 _ q121)) _ q218 :); have q220 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q54 _ q68) _ q219 :);
       have q221 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 13 q18 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 14 q4 31 rfl rfl) q1 q38 _ q220 (@Tropic.checked q6 q25 _ 31 rfl rfl) :);
       have q222 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q221 q131) q137 :); have q223 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q222 q142) q147 :); have q224 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q223 q150) (@Tropic.Mag.forceOut q6 q25 q46 q45 q18 _ (Tropic.spot_intro q6 q25 13 q18 31 rfl rfl) q14 _ (Tropic.spot_intro q6 q25 6 q14 31 rfl rfl) q65 q38 _ (@Tropic.Mag.plus q6 q25 q46 _
       (Tropic.Mag.ofUnit _ _ q46 _ q126) _ (@Tropic.Mag.plus q6 q25 q46 _ q64 _ q66)) (@Tropic.checked q6 q25 _ 31 rfl rfl)) :); (Tropic.Mag.finish _ _ q224 :) :); have q226 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q6 q25 0 q9 31 rfl rfl) q225 :); have q230 := (fun (q192 : ¬Tropic.Cmp q6 q36 q8 q12) => have q227 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q25 4 q12 31 rfl rfl) q192 :);
       have q228 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q226 (Tropic.Pack.spot (Nat.pow 31 4)) q227 :); (Tropic.Lin.finish q6 q25 true q8 true (Tropic.Pack.spot (Nat.pow 31 1))
       (Tropic.spot_intro q6 q25 1 q8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.spot
       (Nat.pow 31 4)))) (Tropic.Lin.plus _ _ _ _ _ q193 _ q228) 0 (@Tropic.checked q6 q25 _ 31 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q56 q8) (HB.a_pos (Slot.I t))) :) :); have q231 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q6 q25 1 q8 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 4 q12 31 rfl rfl) (Classical.byContradiction q230) q60 (Tropic.Mag.twoMark q6 q46) :); have q232 := (Tropic.Mag.plus _ _ _ _ q73 _
       (Tropic.Mag.plus _ _ _ _ q191 _ q231) :); have q237 := (fun (q234 : Tropic.Good q6 true false q12) => have q235 := (Tropic.Step.sign_zero _ _ q234 (@Iff.mp _ _ (@Tropic.Op.leSub q6 q7 q11) (@Params.b_le t)) :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q230) q60 q235 :) :); have q239 := (fun (q233 : ¬Tropic.Promo q6 true q12 q7) => Tropic.Lin.finish q6 q25 true q12 false (Tropic.Pack.spot (Nat.pow 31 4))
       (Tropic.spot_intro q6 q25 4 q12 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 31 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 0)) 2))) (@Tropic.Lin.plus q6 q25 _ q12 _ (@Tropic.Lin.ofZero q6 q25 _ q12 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q31)) _ (@Tropic.Lin.plus q6 q25 _ q12 _
       (@Tropic.Lin.ofNotPromo q6 q25 q12 _ q7 _ (Tropic.spot_intro q6 q25 2 q7 31 rfl rfl) q233) _ q167)) 0 (@Tropic.checked q6 q25 _ 31 rfl rfl) q237 :); have q240 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q239) :);
       have q241 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q230) q60 :); have q242 := (Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q6 q25 4 q12 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 2 q7 31 rfl rfl) q240 q241
       (Tropic.Mag.twoMark q6 q46) :); have q243 := (Tropic.Mag.plus _ _ _ _ q121 _ (Tropic.Mag.plus _ _ _ _ q242 _ q216) :); have q244 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q54 _ q68) _
       (Tropic.Mag.plus _ _ _ _ q232 _ q243) :); have q245 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 13 q18 31 rfl rfl) _ _ (Tropic.spot_intro q6 q25 14 q4 31 rfl rfl) q1 q38 _ q244
       (@Tropic.checked q6 q25 _ 31 rfl rfl) :); have q246 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q245 q131) q137 :); have q247 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q246 q142) q147 :);
       have q248 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q247 q150) (@Tropic.Mag.forceOut q6 q25 q46 q45 q18 _ (Tropic.spot_intro q6 q25 13 q18 31 rfl rfl) q14 _ (Tropic.spot_intro q6 q25 6 q14 31 rfl rfl) q65 q38 _
       (@Tropic.Mag.plus q6 q25 q46 _ (Tropic.Mag.ofUnit _ _ q46 _ q126) _ (@Tropic.Mag.plus q6 q25 q46 _ q64 _ q66)) (@Tropic.checked q6 q25 _ 31 rfl rfl)) :); (Tropic.Mag.finish _ _ q248 :) :);
       have q250 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q25 2 q7 31 rfl rfl) q249 :); have q253 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) q250 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 4))) q252 :); (Tropic.Lin.finish q6 q25 true q9 true (Tropic.Pack.spot (Nat.pow 31 0)) (@Tropic.spot_intro _ _ 0 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4))
                                    (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 31 4))))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q253) 1 (@Tropic.checked q6 q25 _ 31 rfl rfl) q256 :)
     exact Classical.byContradiction q258)
  le_hi_ker := by
    intro s t p k e h1 h2
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @LensPage.le_hi_ker _ _ (@Pages.toLensPage _ _ qi1) _ _ _ _ _ h1 h2
     have q2 := @fly z ρ o F t p Mode.canon Mode.canon (Params.vertical z.toParams p (Params.powMat z.toParams p (hnatCast e)))
     have q3 := @Portal.Maps.range _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Plates.powY (KitParts.out o) t p Mode.canon e) q2
     have q4 := Rules.sub_le q3 (Portal.Maps.ker (@hi z ρ o F s t p))
     exact Sends.atHigh _ q1 q4)
  hi_ker_le := by
    intro s t p k e h1 h2
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @LensPage.hi_ker_le _ _ (@Pages.toLensPage _ _ qi1) _ _ _ _ _ h1 h2
     have q2 := @fly z ρ o F t p Mode.canon Mode.canon (Params.vertical z.toParams p (Params.powMat z.toParams p (hnatCast e)))
     have q3 := @Portal.Maps.range _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Plates.powY (KitParts.out o) t p Mode.canon e) q2
     have q4 := Rules.sub_le (Portal.Maps.ker (@hi z ρ o F s t p)) q3
     exact Sends.atHigh _ q1 q4)
  lo_ker_layer := by
    intro s t p k w h1 h2 h3
    (suffices q0 : Scale.Mod ρ.L ((Slot.t t - (Slot.t s - Slot.t w)) * HPrime.log p / Slot.b t) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @LensPage.lo_ker_layer _ _ (@Pages.toLensPage _ _ qi1) _ _ _ _ _ h1 h2 h3
        have q2 := Chassis.C._proof_2 z.toChassis
        let q3 := (Slot.t t - (Slot.t s - Slot.t w)) * HPrime.log p / Slot.b t
        have q4 := Chassis.C._proof_2 ((KitParts.out o).toChassis)
        have q5 := @Rules.sub_le _ _ _ _ _ _ _ _ _ _ _ (Obj.rollIm (Plates.Y z s p Mode.canon) (Scale.res z.G q3)) _ (Obj.rollIm (Plates.Y (KitParts.out o) s p Mode.canon) (Scale.res (KitParts.out o).G q3))
          (@Portal.Matches.inf _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Maps.ker _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@lo z ρ o F s t p)) (@Portal.Maps.ker _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@resY z ρ o F s w p _)))
          (@Portal.Gentle.roll _ _ _ _ _ _ _ _ _ _ _ _ (@gentle_Y z ρ o F s p _) _ _ _ _ (@Portal.top _ _ _ _ _ _ _ _ _ _) (@Tune.fix_res _ _ _ _ q0))
        exact Sends.atHigh _ q1 q5))
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Slot.t t - (Slot.t s - Slot.t w)
     let q3 := q2 * HPrime.log p
     let q4 := q3 / Slot.b t
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Tropic.Step.two q7
     let q9 := HB.a (Slot.I t)
     let q10 := HB.b (Slot.I t)
     let q11 := Scale.v ρ.L
     let q12 := Tropic.Step.one q7
     have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q14 := (KitParts.out o).toParams
     have q15 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q11 q12) (Iff.refl (¬Grow 2 (Scale.v q14.G) 1)) (And.left (Settings.on_G q14.toSettings))
     let q16 := z.toSettings
     have q17 := And.right (@And.right _ _ (Settings.on_G q14.toSettings))
     have q18 := Tropic.Step.cmp_link q7 (Scale.v q16.sharp) q11 q12 q17 (Tropic.Step.cmp_z _ _ _ _ q15)
     let q22 := Tropic.Op.sub q7 q10 (2 * Slot.a t)
     let q23 := (Slot.a t)⁻¹
     let q24 := Params.slotCap q14
     let q25 := Params.floorWide q14
     let q26 := Scale.v (Params.d q14)
     let q27 := Scale.v q16.h
     let q28 := Tropic.Op.sub q7 (Slot.t s) q24
     let q29 := Tropic.Op.sub q7 (Slot.t t) q24
     let q30 := Tropic.Op.sub q7 (Slot.t w) q24
     let q31 : (Tropic.Basis q7) := { base := 29, env := Tropic.fork q7 14 (Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q10) (Tropic.fork q7 1 (fun h => q9) fun h => q22)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h =>
                                        Tropic.Op.sub q7 q23 q24) fun h => q24) (Tropic.fork q7 5 (fun h => q23) fun h => q12))) (Tropic.fork q7 10 (Tropic.fork q7 8 (Tropic.fork q7 7 (fun h => q4) fun h => q2) (Tropic.fork q7 9 (fun h =>
                                        HPrime.log p) fun h => q3)) (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => Tropic.Op.inv q7 q10) fun h => Tropic.Step.cost q7 q24) (Tropic.fork q7 13 (fun h => q25) fun h =>
                                        Tropic.Step.cost q7 q25)))) (Tropic.fork q7 22 (Tropic.fork q7 18 (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => q26) fun h => Tropic.Step.cost q7 q26) (Tropic.fork q7 17 (fun h => q16.bar) fun h =>
       q27)) (Tropic.fork q7 20 (Tropic.fork q7 19 (fun h => Tropic.Step.cost q7 q27) fun h => q11) (Tropic.fork q7 21 (fun h => Tropic.Step.cost q7 q11) fun h => q28))) (Tropic.fork q7 26 (Tropic.fork q7 24 (Tropic.fork q7 23 (fun h =>
       Slot.t s) fun h => q29) (Tropic.fork q7 25 (fun h => Slot.t t) fun h => Slot.t s - Slot.t w)) (Tropic.fork q7 28 (Tropic.fork q7 27 (fun h => Slot.t w) fun h => q30) (Tropic.fork q7 29 (fun h => 2 * Slot.a t) fun h =>
       Tropic.Op.sub q7 q10 q9)))) }
     have q32 := Tropic.spot_intro q7 q31 9 (HPrime.log p) 29 rfl rfl
     let q34 := Scale.v q14.u
     let q35 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q11 q24) q25) q26) (Scale.v q16.r)) q27) q34
     have q36 := Tropic.spot_intro q7 q31 11 (Tropic.Op.inv q7 q10) 29 rfl rfl
     have q38 := Tropic.Step.inv_good q7 q10 (Tropic.Op.inv q7 q10) rfl false false
     let q45 := Tropic.Step.zero q7
     have q49 := fun (q44 : Tropic.Good q7 false false q9) => have q46 := (Iff.mpr (Tropic.Step.inv_good q7 q9 q23 rfl false false) q44 :); have q47 := (Iff.mp (Tropic.Step.inv_good q7 q9 q23 rfl true true)
       (Tropic.Step.of_zero q7 q23 true q46) :); (@Iff.mp (0 < q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 q45 q9) (HB.a_pos (Slot.I t)) q47 :)
     have q50 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q31 1 q9 29 rfl rfl) _ _ (Tropic.spot_intro q7 q31 5 q23 29 rfl rfl) rfl q49
     have q51 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q35 _ q27 (@Tropic.Mag.leftMark q7 q35 _ q34 (@Tropic.Mag.rootMark q7 q35)))
     have q52 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q51)
     have q53 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q31 12 _ 29 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q52)
     have q54 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q50) _ (Tropic.Mag.times _ _ _ _ q53 2)
     have q56 := @Iff.mp _ (¬Tropic.Cmp q7 q34 q24 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q14)))
     have q57 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q31 12 _ 29 rfl rfl) (Tropic.Step.cost_lb q7 q24) (Tropic.Step.cmp_z _ _ _ _ q56) (Tropic.Mag.twoMark q7 q35)
     have q64 := Tropic.spot_intro q7 q31 26 (Slot.t s - Slot.t w) 29 rfl rfl
     have q65 := Tropic.spot_intro q7 q31 27 (Slot.t w) 29 rfl rfl
     have q66 := Tropic.spot_intro q7 q31 23 (Slot.t s) 29 rfl rfl
     have q67 := Tropic.Lin.radd _ _ _ _ q64 _ _ q65 _ _ q66 (Tropic.Op.subRow q7 (Slot.t s) (Slot.t w))
     have q68 := Tropic.Lin.rzPlus _ _ _ q67 _ (@Tropic.Lin.rzNeg q7 q31 _ (@Tropic.Lin.radd q7 q31 q2 _ (Tropic.spot_intro q7 q31 8 q2 29 rfl rfl) _ _ q64 _ _ (@Tropic.spot_intro q7 q31 25 _ 29 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
     have q69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q31 _ (@Tropic.Lin.radd q7 q31 q28 _ (@Tropic.spot_intro q7 q31 22 q28 29 rfl rfl) q24 _ (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) _ _ q66 (@Tropic.Op.subRow q7 _ q24))) _
       (@Tropic.Lin.rzPlus q7 q31 _ (@Tropic.Lin.radd q7 q31 q29 _ (@Tropic.spot_intro q7 q31 24 q29 29 rfl rfl) q24 _ (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q31 25 _ 29 rfl rfl)
       (@Tropic.Op.subRow q7 _ q24)) _ (@Tropic.Lin.radd q7 q31 q30 _ (Tropic.spot_intro q7 q31 28 q30 29 rfl rfl) q24 _ (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) _ _ q65 (@Tropic.Op.subRow q7 _ q24)))
     have q70 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzPlus _ _ _ q68 _ q69)
     have q75 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q23 q24)) (Tropic.Op.leSub q7 q23 q24) (@And.left _ _ (@And.right _ _ (@Params.Pairing.high q14 s t p k h1)))
     have q76 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q7 q31 3 _ 29 rfl rfl) q75
     have q81 := fun (q79 : Tropic.Good q7 true true q23) => @Iff.mp (0 < q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 q45 q9) (HB.a_pos (Slot.I t)) (@Iff.mp _ _ (Tropic.Step.inv_good q7 q9 q23 rfl true true) q79)
     have q83 := fun (q73 : ¬Tropic.Cmp q7 q8 q23 q24) => have q74 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) q73 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 4))) q74 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q76 :); have q78 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q31 _ q23 _ (@Tropic.Lin.radd q7 q31 _ _ (@Tropic.spot_intro q7 q31 3 _ 29 rfl rfl) q24 _
       (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) q23 _ (Tropic.spot_intro q7 q31 5 q23 29 rfl rfl) (@Tropic.Op.subRow q7 q23 q24))) _ q77 :);
       (Tropic.Lin.finish q7 q31 true q23 true (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.spot_intro q7 q31 5 q23 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot
          (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))) q78 0
          (@Tropic.checked q7 q31 _ 29 rfl rfl) q81 :)
     have q86 := fun (q84 : Tropic.Good q7 false false q23) => @Iff.mp (0 < q9) (¬Tropic.Good q7 true true q9) (Tropic.Op.ltNot q7 q45 q9) (HB.a_pos (Slot.I t)) (@Iff.mp _ _ (Tropic.Step.inv_good q7 q9 q23 rfl true true)
       (@Tropic.Step.of_zero q7 q23 _ q84))
     have q87 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 5 q23 29 rfl rfl) _ _ (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) (Classical.byContradiction q83) q86 (Tropic.Mag.twoMark q7 q35)
     have q97 := @Iff.mp _ (¬Tropic.Cmp q7 q24 q25 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q14)))
     have q98 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q31 6 q12 29 rfl rfl)
     have q99 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q31 14 _ 29 rfl rfl) (@Tropic.Mag.rightMark q7 q35 _ q25 (Tropic.Mag.leftMark _ _ _ _ q51))
     have q100 := @Iff.mp _ (¬Tropic.Cmp q7 q34 q25 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q14)))
     have q101 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q31 13 q25 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q31 14 _ 29 rfl rfl) (Tropic.Step.cost_lb q7 q25) (Tropic.Step.cmp_z _ _ _ _ q100) (Tropic.Mag.twoMark q7 q35)
     have q102 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q98) _ (Tropic.Mag.plus _ _ _ _ q99 _ q101)
     have q103 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 6 q12 29 rfl rfl) _ _ (Tropic.spot_intro q7 q31 13 q25 29 rfl rfl) q97 q18 _ q102 (@Tropic.checked q7 q31 _ 29 rfl rfl)
     have q104 := @Iff.mp _ (¬Tropic.Cmp q7 q25 q26 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q14)))
     have q105 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q31 16 _ 29 rfl rfl) (@Tropic.Mag.rightMark q7 q35 _ q26 q51)
     have q106 := @Iff.mp _ (¬Tropic.Cmp q7 q34 q26 q12) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q14))
     have q107 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q31 15 q26 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q31 16 _ 29 rfl rfl) (Tropic.Step.cost_lb q7 q26) (Tropic.Step.cmp_z _ _ _ _ q106) (Tropic.Mag.twoMark q7 q35)
     have q108 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q98) _ (Tropic.Mag.plus _ _ _ _ q105 _ q107)
     have q109 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 6 q12 29 rfl rfl) _ _ (Tropic.spot_intro q7 q31 15 q26 29 rfl rfl) q104 q18 _ q108 (@Tropic.checked q7 q31 _ 29 rfl rfl)
     have q111 := @Iff.mp _ (¬Tropic.Cmp q7 q34 q16.bar q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q16))
     have q112 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q35 _ q27 (@Tropic.Mag.leftMark q7 q35 _ q34 (@Tropic.Mag.rootMark q7 q35)))
     have q113 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 q31 17 _ 29 rfl rfl) _ _ (Tropic.spot_intro q7 q31 6 q12 29 rfl rfl) (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ q111) q112
     have q114 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 6 q12 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q31 17 _ 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q14))) q18 _ q113
       (@Tropic.checked q7 q31 _ 29 rfl rfl)
     have q115 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q31 19 _ 29 rfl rfl) (@Tropic.Mag.rightMark q7 q35 _ q27 (@Tropic.Mag.leftMark q7 q35 _ q34 (@Tropic.Mag.rootMark q7 q35)))
     have q116 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q16.r) q27 q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
     have q117 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q31 18 q27 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q31 19 _ 29 rfl rfl) (Tropic.Step.cost_lb q7 q27) (Tropic.Step.cmp_z _ _ _ _ q116) (Tropic.Mag.twoMark q7 q35)
     have q118 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q98) _ (Tropic.Mag.plus _ _ _ _ q115 _ q117)
     have q119 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 6 q12 29 rfl rfl) _ _ (Tropic.spot_intro q7 q31 18 q27 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))) q18 _ q118
       (@Tropic.checked q7 q31 _ 29 rfl rfl)
     have q121 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q98) _ (@Tropic.Mag.plus q7 q31 q35 _ (@Tropic.Mag.marked q7 q31 q35 q11 _ (@Tropic.spot_intro q7 q31 21 _ 29 rfl rfl) (@Tropic.Mag.leftMark q7 q35 q11 q24 q52)) _
       (@Tropic.Mag.weak q7 q31 q35 q8 q11 _ (Tropic.spot_intro q7 q31 20 q11 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q31 21 _ 29 rfl rfl) (@Tropic.Step.cost_lb q7 q11) (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Mag.twoMark q7 q35)))
     have q122 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 6 q12 29 rfl rfl) _ _ (Tropic.spot_intro q7 q31 20 q11 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _
       (Settings.on_G q14.toSettings)))) q18 _ q121 (@Tropic.checked q7 q31 _ 29 rfl rfl)
     have q131 := fun (q129 : ¬Tropic.Good q7 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q45 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q129)
     have q132 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ q66 (Classical.byContradiction q131)
     have q137 := @Iff.mp _ (Tropic.Good q7 true true q28) (Tropic.Op.leSub q7 (Slot.t s) q24) (@And.right _ _ (@And.right _ _ (@Params.Pairing.low q14 s t p k h1)))
     have q154 := Tropic.spot_intro q7 q31 25 (Slot.t t) 29 rfl rfl
     have q157 := fun (q155 : ¬Tropic.Good q7 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q7 true true (Slot.t t)) (Tropic.Op.ltNot q7 q45 (Slot.t t)) (Slot.t_pos t) (Tropic.Step.sign_cover _ _ q155)
     have q158 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ q154 (Classical.byContradiction q157)
     have q163 := @Iff.mp _ (Tropic.Good q7 true true q29) (Tropic.Op.leSub q7 (Slot.t t) q24) (@And.right _ _ (@And.right _ _ (@Params.Pairing.high q14 s t p k h1)))
     have q188 := fun (q186 : ¬Tropic.Good q7 true false (Slot.t w)) => @Iff.mp (0 < Slot.t w) (¬Tropic.Good q7 true true (Slot.t w)) (Tropic.Op.ltNot q7 q45 (Slot.t w)) (Slot.t_pos w) (Tropic.Step.sign_cover _ _ q186)
     have q189 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ q65 (Classical.byContradiction q188)
     have q194 := And.right (@And.right _ _ (@Params.Live.mono q14 s w (@Params.Pairing.low q14 s t p k h1) h2))
     have q195 := @Iff.mp _ (Tropic.Good q7 true true q30) (Tropic.Op.leSub q7 (Slot.t w) q24) q194
     have q204 := Tropic.checked q7 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot
       (Nat.pow 29 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 28)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 28))))))))) 29 rfl rfl
     have q211 := Tropic.spot_intro q7 q31 29 (2 * Slot.a t) 29 rfl rfl
     have q212 := Tropic.Op.scaleMul q7 2 q9 (2 * Slot.a t) 1 2 rfl (Tropic.Op.castRow q7 2)
     have q213 := Tropic.Lin.rscale _ _ _ _ q211 _ _ (Tropic.spot_intro q7 q31 1 q9 29 rfl rfl) _ _ q212
     have q214 := Tropic.Lin.rzPlus _ _ _ q213 _ (@Tropic.Lin.rzNeg q7 q31 _ (@Tropic.Lin.radd q7 q31 q22 _ (Tropic.spot_intro q7 q31 2 q22 29 rfl rfl) _ _ q211 q10 _ (Tropic.spot_intro q7 q31 0 q10 29 rfl rfl)
       (@Tropic.Op.subRow q7 q10 _)))
     have q301 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q31 _ (@Tropic.Lin.radd q7 q31 _ _ (@Tropic.spot_intro q7 q31 30 _ 29 rfl rfl) q9 _ (Tropic.spot_intro q7 q31 1 q9 29 rfl rfl) q10 _
       (Tropic.spot_intro q7 q31 0 q10 29 rfl rfl) (@Tropic.Op.subRow q7 q10 q9))) 2
     have q302 := Tropic.Lin.rzPlus _ _ _ q301 _ (@Tropic.Lin.rzPlus q7 q31 _ (@Tropic.Lin.rzNeg q7 q31 _ q213) _ (@Tropic.Lin.radd q7 q31 q22 _ (Tropic.spot_intro q7 q31 2 q22 29 rfl rfl) _ _ q211 q10 _
       (Tropic.spot_intro q7 q31 0 q10 29 rfl rfl) (@Tropic.Op.subRow q7 q10 _)))
     have q306 := fun (q304 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q10 q9)) => Iff.mp (Tropic.Op.ltNot q7 q9 q10) (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q10 q9) (@Tropic.Step.sign_cover q7 _ q304))
     have q307 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q7 q31 30 _ 29 rfl rfl) (Classical.byContradiction q306)
     have q308 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 30)) q307 2
     have q320 := Tropic.checked q7 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))) 29 rfl rfl
     have q322 := fun (q1 : ¬Scale.Mod ρ.L q4) => have q21 := (fun (q19 : Tropic.Good q7 false false q3) => have q20 := (Tropic.Step.prod_left q7 q3 (Tropic.Op.inv q7 q10) q4 (Tropic.Op.divRow q7 q3 q10) q19 :);
       (Tropic.Step.cmp_z q7 q11 q4 q12 q1 q20 :) :); have q33 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q31 8 q2 29 rfl rfl) _ _ q32 _ _ (Tropic.spot_intro q7 q31 10 q3 29 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q3) q21 :);
       have q40 := (fun (q37 : Tropic.Good q7 false false q10) => have q39 := (Tropic.Step.prod_right _ q3 _ q4 (Tropic.Op.divRow q7 q3 q10) (Iff.mpr q38 q37) :); (Tropic.Step.cmp_z q7 q11 q4 q12 q1 q39 :) :);
       have q41 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q31 0 q10 29 rfl rfl) _ _ q36 rfl q40 :); have q42 := (Tropic.Mag.ofUnit _ _ q35 _ (Tropic.Mag.negUnit _ _ _ q41) :); have q43 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.ofUnit _ _ q35 _ q33) _ q42 :); have q55 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q31 q35 _ (@Tropic.Mag.ofMul q7 q31 q3 _ (Tropic.spot_intro q7 q31 10 q3 29 rfl rfl) _ _ q36 q4 _
       (@Tropic.spot_intro q7 q31 7 q4 29 rfl rfl) (Tropic.Op.divRow q7 q3 q10) (@Tropic.Step.cmp_z q7 q11 q4 q12 q1))) _ q54 :); have q61 := (fun (q58 : Tropic.Good q7 false false (HPrime.log p)) =>
       have q59 := (Tropic.Step.prod_right q7 q2 (HPrime.log p) q3 rfl q58 :); have q60 := (Tropic.Step.prod_left q7 q3 (Tropic.Op.inv q7 q10) q4 (Tropic.Op.divRow q7 q3 q10) q59 :); (Tropic.Step.cmp_z q7 q11 q4 q12 q1 q60 :) :);
       have q62 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ (Tropic.spot_intro q7 q31 6 q12 29 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p _ p) (@Params.Pairing.has q14 s t p k h1)) q61 (@Tropic.Mag.rightMark q7 q35 _ q34
       (@Tropic.Mag.rootMark q7 q35)) :); have q91 := (fun (q88 : Tropic.Good q7 false false q2) => have q89 := (Tropic.Step.prod_left q7 q2 (HPrime.log p) q3 rfl q88 :); have q90 := (Tropic.Step.prod_left q7 q3 (Tropic.Op.inv q7 q10) q4
       (Tropic.Op.divRow q7 q3 q10) q89 :); (Tropic.Step.cmp_z q7 q11 q4 q12 q1 q90 :) :); have q209 := (fun (q5 : Tropic.Cmp q7 q8 q9 q10) => have q72 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 1 q9 29 rfl rfl) _ _
       (Tropic.spot_intro q7 q31 0 q10 29 rfl rfl) q5 q49 (Tropic.Mag.twoMark q7 q35) :); have q124 := (fun (q71 : Tropic.Cmp q7 q8 q2 q24) => have q92 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 8 q2 29 rfl rfl) _ _
       (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) q71 q91 (Tropic.Mag.twoMark q7 q35) :); have q93 := (Tropic.Mag.plus _ _ _ _ q72 _ (Tropic.Mag.plus _ _ _ _ q87 _ q92) :); have q94 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.plus q7 q31 q35 _ (Tropic.Mag.times _ _ _ _ q57 2) _ q62) _ q93 :); have q95 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q55) _ q94 :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q31 6 q12 29 rfl rfl) _ _ (Tropic.spot_intro q7 q31 7 q4 29 rfl rfl) q1 q18 _ q95 (@Tropic.checked q7 q31 _ 29 rfl rfl) :); have q110 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q96 q103) q109 :);
       have q120 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q110 q114) q119 :); have q123 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q120 q122) (@Tropic.Mag.forceOut q7 q31 q35 q34 q12 _
       (Tropic.spot_intro q7 q31 6 q12 29 rfl rfl) q24 _ (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) q56 q18 _ (@Tropic.Mag.plus q7 q31 q35 _ (Tropic.Mag.ofUnit _ _ q35 _ q98) _ (@Tropic.Mag.plus q7 q31 q35 _ q53 _ q57))
       (@Tropic.checked q7 q31 _ 29 rfl rfl)) :); (Tropic.Mag.finish _ _ q123 :) :); have q125 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) q124 :); have q126 := (Tropic.Lin.plus _ _ _ _ _ q70
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q125 :); have q150 := (fun (q127 : Tropic.Cmp q7 q8 q2 q28) => have q139 := (fun (q136 : Tropic.Good q7 true false q28) => Tropic.Step.cmp_link _ _ _ _ q127 q91
       (Tropic.Step.sign_zero _ _ q136 q137) :); have q141 := (fun (q128 : ¬Tropic.Cmp q7 q8 q28 q24) => have q133 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) q128 :);
       have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 23)) q132 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q133 :); have q135 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q31 _ q28 _
       (@Tropic.Lin.radd q7 q31 q28 _ (Tropic.spot_intro q7 q31 22 q28 29 rfl rfl) q24 _ (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) _ _ q66 (@Tropic.Op.subRow q7 _ q24))) _ q134 :); (Tropic.Lin.finish q7 q31 true q28 false
       (Tropic.Pack.spot (Nat.pow 29 22)) (Tropic.spot_intro q7 q31 22 q28 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 22)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 23)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) q135 0 (@Tropic.checked q7 q31 _ 29 rfl rfl) q139 :) :);
       have q142 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 22 q28 29 rfl rfl) _ _ (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) (Classical.byContradiction q141) (Tropic.Step.cmp_link _ _ _ _ q127 q91)
       (Tropic.Mag.twoMark q7 q35) :); have q143 := (Tropic.Mag.plus _ _ _ _ q72 _ (Tropic.Mag.plus _ _ _ _ q87 _ q142) :); have q144 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q31 q35 _ (Tropic.Mag.times _ _ _ _ q57 2) _
       (@Tropic.Mag.plus q7 q31 q35 _ q62 _ (@Tropic.Mag.weak q7 q31 q35 q8 q2 _ (Tropic.spot_intro q7 q31 8 q2 29 rfl rfl) q28 _ (Tropic.spot_intro q7 q31 22 q28 29 rfl rfl) q127 q91 (Tropic.Mag.twoMark q7 q35)))) _ q143 :);
       have q145 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q55) _ q144 :); have q146 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 6 q12 29 rfl rfl) _ _
       (Tropic.spot_intro q7 q31 7 q4 29 rfl rfl) q1 q18 _ q145 (@Tropic.checked q7 q31 _ 29 rfl rfl) :); have q147 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q146 q103) q109 :); have q148 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q147 q114) q119 :); have q149 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q148 q122) (@Tropic.Mag.forceOut q7 q31 q35 q34 q12 _ (Tropic.spot_intro q7 q31 6 q12 29 rfl rfl) q24 _
       (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) q56 q18 _ (@Tropic.Mag.plus q7 q31 q35 _ (Tropic.Mag.ofUnit _ _ q35 _ q98) _ (@Tropic.Mag.plus q7 q31 q35 _ q53 _ q57)) (@Tropic.checked q7 q31 _ 29 rfl rfl)) :);
       (Tropic.Mag.finish _ _ q149 :) :); have q151 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q31 22 q28 29 rfl rfl) q150 :); have q176 := (fun (q152 : Tropic.Cmp q7 q8 q2 q29) => have q165 := (fun
       (q162 : Tropic.Good q7 true false q29) => Tropic.Step.cmp_link _ _ _ _ q152 q91 (Tropic.Step.sign_zero _ _ q162 q163) :); have q167 := (fun (q153 : ¬Tropic.Cmp q7 q8 q29 q24) => have q159 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) q153 :); have q160 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 25)) q158 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q159 :); have q161 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q7 q31 _ q29 _ (@Tropic.Lin.radd q7 q31 q29 _ (Tropic.spot_intro q7 q31 24 q29 29 rfl rfl) q24 _ (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q31 25 _ 29 rfl rfl)
       (@Tropic.Op.subRow q7 _ q24))) _ q160 :); (Tropic.Lin.finish q7 q31 true q29 false (Tropic.Pack.spot (Nat.pow 29 24)) (Tropic.spot_intro q7 q31 24 q29 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 29 24)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 25)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 25)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 4))))) q161 0 (@Tropic.checked q7 q31 _ 29 rfl rfl) q165 :) :); have q168 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 24 q29 29 rfl rfl) _ _ (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl)
       (Classical.byContradiction q167) (Tropic.Step.cmp_link _ _ _ _ q152 q91) (Tropic.Mag.twoMark q7 q35) :); have q169 := (Tropic.Mag.plus _ _ _ _ q72 _ (Tropic.Mag.plus _ _ _ _ q87 _ q168) :); have q170 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.plus q7 q31 q35 _ (Tropic.Mag.times _ _ _ _ q57 2) _ (@Tropic.Mag.plus q7 q31 q35 _ q62 _ (@Tropic.Mag.weak q7 q31 q35 q8 q2 _ (Tropic.spot_intro q7 q31 8 q2 29 rfl rfl) q29 _
       (Tropic.spot_intro q7 q31 24 q29 29 rfl rfl) q152 q91 (Tropic.Mag.twoMark q7 q35)))) _ q169 :); have q171 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q55) _ q170 :); have q172 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q31 6 q12 29 rfl rfl) _ _ (Tropic.spot_intro q7 q31 7 q4 29 rfl rfl) q1 q18 _ q171 (@Tropic.checked q7 q31 _ 29 rfl rfl) :); have q173 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q172 q103) q109 :); have q174 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q173 q114) q119 :); have q175 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q174 q122)
       (@Tropic.Mag.forceOut q7 q31 q35 q34 q12 _ (Tropic.spot_intro q7 q31 6 q12 29 rfl rfl) q24 _ (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) q56 q18 _ (@Tropic.Mag.plus q7 q31 q35 _ (Tropic.Mag.ofUnit _ _ q35 _ q98) _
       (@Tropic.Mag.plus q7 q31 q35 _ q53 _ q57)) (@Tropic.checked q7 q31 _ 29 rfl rfl)) :); (Tropic.Mag.finish _ _ q175 :) :); have q177 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q31 24 q29 29 rfl rfl) q176 :);
       have q182 := (fun (q63 : ¬Tropic.Cmp q7 q8 q2 q30) => have q178 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q31 28 q30 29 rfl rfl) q63 :); have q179 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 24))) q177 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 28))) q178 :); have q180 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 22)) q151 _ q179 :); (Tropic.Lin.finish q7 q31 false q2 true
       (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.spot_intro q7 q31 8 q2 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 26))
       (Tropic.Pack.spot (Nat.pow 29 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 23)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 26))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 25)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 22)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 24)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 25)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 28)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 27))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 29 22)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 28)))))) (Tropic.Lin.plus _ _ _ _ _ q126 _ q180) 0
       (@Tropic.checked q7 q31 _ 29 rfl rfl) q91 :) :); have q183 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 8 q2 29 rfl rfl) _ _ (Tropic.spot_intro q7 q31 28 q30 29 rfl rfl) (Classical.byContradiction q182) q91
       (Tropic.Mag.twoMark q7 q35) :); have q184 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q57 2) _ (Tropic.Mag.plus _ _ _ _ q62 _ q183) :); have q197 := (fun (q193 : Tropic.Good q7 true false q30) =>
       Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q182) q91 (Tropic.Step.sign_zero _ _ q193 q195) :); have q199 := (fun (q185 : ¬Tropic.Cmp q7 q8 q30 q24) => have q190 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) q185 :); have q191 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 27)) q189 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q190 :); have q192 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q7 q31 _ q30 _ (@Tropic.Lin.radd q7 q31 q30 _ (Tropic.spot_intro q7 q31 28 q30 29 rfl rfl) q24 _ (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) _ _ q65 (@Tropic.Op.subRow q7 _ q24))) _ q191 :);
       (Tropic.Lin.finish q7 q31 true q30 false (Tropic.Pack.spot (Nat.pow 29 28)) (Tropic.spot_intro q7 q31 28 q30 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 28)) (Tropic.Pack.spot
       (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 27)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) q192 0
       (@Tropic.checked q7 q31 _ 29 rfl rfl) q197 :) :); have q200 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q182) q91 :); have q201 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 28 q30 29 rfl rfl) _ _
       (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) (Classical.byContradiction q199) q200 (Tropic.Mag.twoMark q7 q35) :); have q202 := (Tropic.Mag.plus _ _ _ _ q72 _ (Tropic.Mag.plus _ _ _ _ q87 _ q201) :);
       have q203 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q55) _ (Tropic.Mag.plus _ _ _ _ q184 _ q202) :); have q205 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 6 q12 29 rfl rfl) _ _
       (Tropic.spot_intro q7 q31 7 q4 29 rfl rfl) q1 q18 _ q203 q204 :); have q206 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q205 q103) q109 :); have q207 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q206 q114) q119 :); have q208 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q207 q122) (@Tropic.Mag.forceOut q7 q31 q35 q34 q12 _ (Tropic.spot_intro q7 q31 6 q12 29 rfl rfl) q24 _
       (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) q56 q18 _ (@Tropic.Mag.plus q7 q31 q35 _ (Tropic.Mag.ofUnit _ _ q35 _ q98) _ (@Tropic.Mag.plus q7 q31 q35 _ q53 _ q57)) (@Tropic.checked q7 q31 _ 29 rfl rfl)) :);
       (Tropic.Mag.finish _ _ q208 :) :); have q292 := (fun (q215 : Tropic.Promo q7 true q9 q10) => have q224 := (fun (q217 : Tropic.Cmp q7 q8 q2 q24) => have q218 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q31 q35 _
       (Tropic.Mag.times _ _ _ _ q57 2) _ q62) _ (@Tropic.Mag.plus q7 q31 q35 _ (@Tropic.Mag.weak q7 q31 q35 q8 q9 _ (Tropic.spot_intro q7 q31 1 q9 29 rfl rfl) q10 _ (Tropic.spot_intro q7 q31 0 q10 29 rfl rfl)
       (@Tropic.Step.promo_cmp q7 q9 q10 _ q215) q49 (Tropic.Mag.twoMark q7 q35)) _ (@Tropic.Mag.plus q7 q31 q35 _ q87 _ (@Tropic.Mag.weak q7 q31 q35 q8 q2 _ (Tropic.spot_intro q7 q31 8 q2 29 rfl rfl) q24 _
       (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) q217 q91 (Tropic.Mag.twoMark q7 q35)))) :); have q219 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q55) _ q218 :); have q220 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q31 6 q12 29 rfl rfl) _ _ (Tropic.spot_intro q7 q31 7 q4 29 rfl rfl) q1 q18 _ q219 (@Tropic.checked q7 q31 _ 29 rfl rfl) :); have q221 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q220 q103) q109 :); have q222 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q221 q114) q119 :); have q223 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q222 q122)
       (@Tropic.Mag.forceOut q7 q31 q35 q34 q12 _ (Tropic.spot_intro q7 q31 6 q12 29 rfl rfl) q24 _ (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) q56 q18 _ (@Tropic.Mag.plus q7 q31 q35 _ (Tropic.Mag.ofUnit _ _ q35 _ q98) _
       (@Tropic.Mag.plus q7 q31 q35 _ q53 _ q57)) (@Tropic.checked q7 q31 _ 29 rfl rfl)) :); (Tropic.Mag.finish _ _ q223 :) :); have q225 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) q224 :);
       have q226 := (Tropic.Lin.plus _ _ _ _ _ q70 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q225 :); have q228 := (Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q31 1 q9 29 rfl rfl) _ _
       (Tropic.spot_intro q7 q31 0 q10 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q215) q49 (Tropic.Mag.twoMark q7 q35) :); have q246 := (fun (q227 : Tropic.Cmp q7 q8 q2 q28) => have q235 := (fun (q233 : Tropic.Good q7 true false q28) =>
       Tropic.Step.cmp_link _ _ _ _ q227 q91 (Tropic.Step.sign_zero _ _ q233 q137) :); have q237 := (fun (q229 : ¬Tropic.Cmp q7 q8 q28 q24) => have q230 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) q229 :); have q231 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 23)) q132 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q230 :); have q232 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q7 q31 _ q28 _ (@Tropic.Lin.radd q7 q31 q28 _ (Tropic.spot_intro q7 q31 22 q28 29 rfl rfl) q24 _ (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) _ _ q66 (@Tropic.Op.subRow q7 _ q24))) _ q231 :);
       (Tropic.Lin.finish q7 q31 true q28 false (Tropic.Pack.spot (Nat.pow 29 22)) (Tropic.spot_intro q7 q31 22 q28 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 22)) (Tropic.Pack.spot
       (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 23)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) q232 0
       (@Tropic.checked q7 q31 _ 29 rfl rfl) q235 :) :); have q238 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 22 q28 29 rfl rfl) _ _ (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) (Classical.byContradiction q237)
       (Tropic.Step.cmp_link _ _ _ _ q227 q91) (Tropic.Mag.twoMark q7 q35) :); have q239 := (Tropic.Mag.plus _ _ _ _ q228 _ (Tropic.Mag.plus _ _ _ _ q87 _ q238) :); have q240 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q31 q35 _
       (Tropic.Mag.times _ _ _ _ q57 2) _ (@Tropic.Mag.plus q7 q31 q35 _ q62 _ (@Tropic.Mag.weak q7 q31 q35 q8 q2 _ (Tropic.spot_intro q7 q31 8 q2 29 rfl rfl) q28 _ (Tropic.spot_intro q7 q31 22 q28 29 rfl rfl) q227 q91
       (Tropic.Mag.twoMark q7 q35)))) _ q239 :); have q241 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q55) _ q240 :); have q242 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 6 q12 29 rfl rfl) _ _
       (Tropic.spot_intro q7 q31 7 q4 29 rfl rfl) q1 q18 _ q241 (@Tropic.checked q7 q31 _ 29 rfl rfl) :); have q243 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q242 q103) q109 :); have q244 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q243 q114) q119 :); have q245 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q244 q122) (@Tropic.Mag.forceOut q7 q31 q35 q34 q12 _ (Tropic.spot_intro q7 q31 6 q12 29 rfl rfl) q24 _
       (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) q56 q18 _ (@Tropic.Mag.plus q7 q31 q35 _ (Tropic.Mag.ofUnit _ _ q35 _ q98) _ (@Tropic.Mag.plus q7 q31 q35 _ q53 _ q57)) (@Tropic.checked q7 q31 _ 29 rfl rfl)) :);
       (Tropic.Mag.finish _ _ q245 :) :); have q247 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q31 22 q28 29 rfl rfl) q246 :); have q266 := (fun (q248 : Tropic.Cmp q7 q8 q2 q29) => have q255 := (fun
       (q253 : Tropic.Good q7 true false q29) => Tropic.Step.cmp_link _ _ _ _ q248 q91 (Tropic.Step.sign_zero _ _ q253 q163) :); have q257 := (fun (q249 : ¬Tropic.Cmp q7 q8 q29 q24) => have q250 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) q249 :); have q251 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 25)) q158 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q250 :); have q252 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q7 q31 _ q29 _ (@Tropic.Lin.radd q7 q31 q29 _ (Tropic.spot_intro q7 q31 24 q29 29 rfl rfl) q24 _ (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) _ _ q154 (@Tropic.Op.subRow q7 _ q24))) _ q251 :);
       (Tropic.Lin.finish q7 q31 true q29 false (Tropic.Pack.spot (Nat.pow 29 24)) (Tropic.spot_intro q7 q31 24 q29 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 24)) (Tropic.Pack.spot
       (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 25)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) q252 0
       (@Tropic.checked q7 q31 _ 29 rfl rfl) q255 :) :); have q258 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 24 q29 29 rfl rfl) _ _ (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) (Classical.byContradiction q257)
       (Tropic.Step.cmp_link _ _ _ _ q248 q91) (Tropic.Mag.twoMark q7 q35) :); have q259 := (Tropic.Mag.plus _ _ _ _ q228 _ (Tropic.Mag.plus _ _ _ _ q87 _ q258) :); have q260 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q31 q35 _
       (Tropic.Mag.times _ _ _ _ q57 2) _ (@Tropic.Mag.plus q7 q31 q35 _ q62 _ (@Tropic.Mag.weak q7 q31 q35 q8 q2 _ (Tropic.spot_intro q7 q31 8 q2 29 rfl rfl) q29 _ (Tropic.spot_intro q7 q31 24 q29 29 rfl rfl) q248 q91
       (Tropic.Mag.twoMark q7 q35)))) _ q259 :); have q261 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q55) _ q260 :); have q262 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 6 q12 29 rfl rfl) _ _
       (Tropic.spot_intro q7 q31 7 q4 29 rfl rfl) q1 q18 _ q261 (@Tropic.checked q7 q31 _ 29 rfl rfl) :); have q263 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q262 q103) q109 :); have q264 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q263 q114) q119 :); have q265 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q264 q122) (@Tropic.Mag.forceOut q7 q31 q35 q34 q12 _ (Tropic.spot_intro q7 q31 6 q12 29 rfl rfl) q24 _
       (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) q56 q18 _ (@Tropic.Mag.plus q7 q31 q35 _ (Tropic.Mag.ofUnit _ _ q35 _ q98) _ (@Tropic.Mag.plus q7 q31 q35 _ q53 _ q57)) (@Tropic.checked q7 q31 _ 29 rfl rfl)) :);
       (Tropic.Mag.finish _ _ q265 :) :); have q267 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q31 24 q29 29 rfl rfl) q266 :); have q272 := (fun (q216 : ¬Tropic.Cmp q7 q8 q2 q30) =>
       have q268 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q31 28 q30 29 rfl rfl) q216 :); have q269 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 24))) q267 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 28))) q268 :); have q270 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 22)) q247 _ q269 :); (Tropic.Lin.finish q7 q31 false q2 true (Tropic.Pack.spot (Nat.pow 29 8))
       (Tropic.spot_intro q7 q31 8 q2 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 26)) (Tropic.Pack.spot (Nat.pow 29 27)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 23)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 26))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 25)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 22)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 23)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 24)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 29 28)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 27))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 22))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 28)))))) (Tropic.Lin.plus _ _ _ _ _ q226 _ q270) 0 (@Tropic.checked q7 q31 _ 29 rfl rfl) q91 :) :);
       have q273 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 8 q2 29 rfl rfl) _ _ (Tropic.spot_intro q7 q31 28 q30 29 rfl rfl) (Classical.byContradiction q272) q91 (Tropic.Mag.twoMark q7 q35) :);
       have q274 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q57 2) _ (Tropic.Mag.plus _ _ _ _ q62 _ q273) :); have q281 := (fun (q279 : Tropic.Good q7 true false q30) => Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q272) q91 (Tropic.Step.sign_zero _ _ q279 q195) :); have q283 := (fun (q275 : ¬Tropic.Cmp q7 q8 q30 q24) => have q276 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) q275 :); have q277 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 27)) q189 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q276 :); have q278 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q7 q31 _ q30 _ (@Tropic.Lin.radd q7 q31 q30 _ (Tropic.spot_intro q7 q31 28 q30 29 rfl rfl) q24 _ (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) _ _ q65 (@Tropic.Op.subRow q7 _ q24))) _ q277 :);
       (Tropic.Lin.finish q7 q31 true q30 false (Tropic.Pack.spot (Nat.pow 29 28)) (Tropic.spot_intro q7 q31 28 q30 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 28)) (Tropic.Pack.spot
       (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 27)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) q278 0
       (@Tropic.checked q7 q31 _ 29 rfl rfl) q281 :) :); have q284 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q272) q91 :); have q285 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 28 q30 29 rfl rfl) _ _
       (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) (Classical.byContradiction q283) q284 (Tropic.Mag.twoMark q7 q35) :); have q286 := (Tropic.Mag.plus _ _ _ _ q228 _ (Tropic.Mag.plus _ _ _ _ q87 _ q285) :);
       have q287 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q55) _ (Tropic.Mag.plus _ _ _ _ q274 _ q286) :); have q288 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 6 q12 29 rfl rfl) _ _
       (Tropic.spot_intro q7 q31 7 q4 29 rfl rfl) q1 q18 _ q287 q204 :); have q289 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q288 q103) q109 :); have q290 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q289 q114) q119 :); have q291 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q290 q122) (@Tropic.Mag.forceOut q7 q31 q35 q34 q12 _ (Tropic.spot_intro q7 q31 6 q12 29 rfl rfl) q24 _
       (Tropic.spot_intro q7 q31 4 q24 29 rfl rfl) q56 q18 _ (@Tropic.Mag.plus q7 q31 q35 _ (Tropic.Mag.ofUnit _ _ q35 _ q98) _ (@Tropic.Mag.plus q7 q31 q35 _ q53 _ q57)) (@Tropic.checked q7 q31 _ 29 rfl rfl)) :);
       (Tropic.Mag.finish _ _ q291 :) :); have q293 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q10 29 rfl rfl) q292 :); have q298 := (fun (q210 : ¬Tropic.Cmp q7 q8 q9 q22) =>
       have q294 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q31 2 q22 29 rfl rfl) q210 :); have q295 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) q293 (Tropic.Pack.spot
       (Nat.pow 29 2)) q294 :); have q296 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q214) _ q295 :); (Tropic.Lin.finish q7 q31 true q9 true (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.spot_intro q7 q31 1 q9 29 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 29)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.spot
       (Nat.pow 29 2)))) q296 1 (@Tropic.checked q7 q31 _ 29 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q45 q9) (HB.a_pos (Slot.I t))) :) :); have q299 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 1 q9 29 rfl rfl) _ _
       (Tropic.spot_intro q7 q31 2 q22 29 rfl rfl) (Classical.byContradiction q298) q49 (Tropic.Mag.rootMark q7 q8) :); have q314 := (fun (q311 : Tropic.Good q7 true false q22) => have q312 := (Tropic.Step.sign_zero _ _ q311 (@Iff.mp _ _
       (@Tropic.Op.leSub q7 q10 _) (@Params.b_le t)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q298) q49 q312 :) :); have q316 := (fun (q300 : ¬Tropic.Promo q7 true q22 q10) =>
       have q303 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q10 29 rfl rfl) q300 :); have q309 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) q303 _ q308 :);
       have q310 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q302) _ q309 :); (Tropic.Lin.finish q7 q31 true q22 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q7 q31 2 q22 29 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 30)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))))) 2)
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 29)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 29 30)) 2))) q310 0 (@Tropic.checked q7 q31 _ 29 rfl rfl) q314 :) :); have q317 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q316) :); have q318 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q298) q49 :); have q319 := (Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q31 2 q22 29 rfl rfl) _ _ (Tropic.spot_intro q7 q31 0 q10 29 rfl rfl) q317 q318 (Tropic.Mag.rootMark q7 q8) :);
       have q321 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q10 29 rfl rfl) _ _ (Tropic.spot_intro q7 q31 1 q9 29 rfl rfl) q209 q40 _ (Tropic.Mag.plus _ _ _ _ q299 _ q319) q320 :); (Tropic.Mag.finish _ _ q321 :)
     exact Classical.byContradiction q322)
  focus_comm := by
    intro s t p k r u h1 h2 h3 h4
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @LensPage.focus_comm _ _ (@Pages.toLensPage _ _ qi1) _ _ _ _ _ _ h1 h2 h3 h4
     have q2 := Rules.and (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@focus z ρ o F s t r u p) (@lo z ρ o F s t p)) (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
       (@lo z ρ o F r u p) (@resY z ρ o F s r p _))) (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@focus z ρ o F s t r u p) (@hi z ρ o F s t p))
       (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@hi z ρ o F r u p) (@resY z ρ o F t u p _)))
     exact Sends.atHigh _ q1 q2)
  beam_comm := by
    intro s t p k A B h1 h2 h3 h4 h5 h6
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @LensPage.beam_comm _ _ (@Pages.toLensPage _ _ qi1) _ _ _ _ _ _ h1 h2 h3 h4 h5 h6
     have q2 := Rules.and (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@beam z ρ o F s t p A B) (@lo z ρ o F s t p)) (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
       (@lo z ρ o F s t p) (@fly z ρ o F s p _ _ A))) (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@beam z ρ o F s t p A B) (@hi z ρ o F s t p))
       (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@hi z ρ o F s t p) (@fly z ρ o F t p _ _ B)))
     exact Sends.atHigh _ q1 q2)

theorem getDigitPage : DigitPage o.out where
  cut_vy := by
    intro p x y h1 h2 h3 h4
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @DigitPage.cut_vy _ _ (@Pages.toDigitPage _ _ qi1) _ _ _ h1 h2 h3 h4
     exact Sends.atHigh _ q1 (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@cut z ρ o F p y x) (@vy z ρ o F p x y _)) (@Portal.id _ _ _ _ _ _ _ _ _ _)))
  cut_comp := by
    intro p x y w h1 h2 h3 h4 h5 h6
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @DigitPage.cut_comp _ _ (@Pages.toDigitPage _ _ qi1) _ _ _ _ h1 h2 h3 h4 h5 h6
     exact Sends.atHigh _ q1 (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@cut z ρ o F p y x) (@cut z ρ o F p w y)) (@cut z ρ o F p w x)))
  arc_on := by
    intro p x a h1 h2 h3
    (focus (suffices q00 : (∀ (b : NSA.Obj.El (fixed ℝ)), Portal.Maps (F.Vy x p) (F.Vy x p) (Plates.arc z p x a b) (Plates.arc (KitParts.out o) p x a b)) ∧ (@Legal (@RadialView ρ.L (Chassis.sigX (KitParts.out o).toChassis) (Chassis.H
              (KitParts.out o).toChassis) (Sheets.Vy (KitParts.out o).toSheets x p)) (@Space.hom (internalSpace Dyn) ((Chassis.H (KitParts.out o).toChassis).zoneSpace)) _ (Plates.arc (KitParts.out o) p x a)) from (by
        obtain ⟨q0, q01⟩ := q00
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @DigitPage.arc_on _ _ (@Pages.toDigitPage _ _ qi1) _ _ _ h1 h2 h3
        exact Sends.atHigh _ q1 (@sends_on _ _ _ _ _ _ _ _ _ _ _ _ a _ q0 q01)); refine ⟨?_, ?_⟩))
    · intro; (set_option backward.isDefEq.respectTransparency false in
              rename_i qi1
              exact @arc z ρ o F p x a qi1)
    · exact fun I => Plot.app (Plot.app (Plot.app (Plates.legal_arc (KitParts.out o) I) (legal_auto p I)) (legal_auto x I)) (legal_auto a I)
  arc_step := by
    intro p x a b c h1 h2 h3 h4 h5 h6
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @DigitPage.arc_step _ _ (@Pages.toDigitPage _ _ qi1) _ _ _ _ _ h1 h2 h3 h4 h5 h6
     have q2 := @Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ (RadialView.slice (Plates.arc z p x a) b c) (RadialView.slice (Plates.arc (KitParts.out o) p x a) b c) _ _ (@Portal.Maps.sub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@arc z ρ o F p x a c)
       (@arc z ρ o F p x a b)) (@arc z ρ o F p x b c)
     exact Sends.atHigh _ q1 q2)
  arc_shift := by
    intro p x a h1 h2 h3 b  k
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @DigitPage.arc_shift _ _ (@Pages.toDigitPage _ _ qi1) _ _ _ h1 h2 h3 b k
     exact Sends.atHigh _ q1 (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@arc z ρ o F p x _ _) (@arc z ρ o F p x a b)))
  arc_free_mass := by
    intro p x a b h1 h2 h3 h4 h5
    (suffices q0 : Scale.Mod ρ.L (x * (hlog (b / a) / HPrime.log p)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @DigitPage.arc_free_mass _ _ (@Pages.toDigitPage _ _ qi1) _ _ _ _ h1 h2 h3 h4 h5
        exact Sends.atHigh _ q1 (@Rules.free _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@gentle_Vy z ρ o F x p) (@Portal.Maps.range _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@arc z ρ o F p x a b)) _ _ _ _ (@fix_B z ρ o F) (@unit_mul z ρ o F _ _
          (@Tune.fix_res _ _ _ _ q0)))))
    -- As in RC Drizzle
    have lim : 0 ≤ hlog (b/a) ∧ hlog (b/a) ≤ p.log := by
      (suffices q0 : ∀ {a : ℝ}, 0 < a → ∀ {b : ℝ}, a ≤ b → ∀ {p : Nat.Primes}, b ≤ a * Nat.cast p.val → 0 ≤ Real.log (b / a) ∧ Real.log (b / a) ≤ Real.log (Nat.cast p.val) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := fixed ℝ
          have q20 := @instMulHy._proof_1 ℝ Real.instMul a (HPrime.num p)
          have q22 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
          have q32 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv b a
          have q57 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q55 := (fun (q2 : ShelfModel.Sample → ℝ)
            (q3 : Rep q1 a q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q6 :); have q54 := (fun (q8 : Reidx q1)
            (q9 : ∀ (i : ShelfModel.Sample), 0 < q2 (q8.run i)) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q52 := (fun
            (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q8.stage b q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ q10 q12 q11 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q13 :);
            have q51 := (fun (q15 : Reidx q8.stage) (q16 : ∀ (i : ShelfModel.Sample), q2 (q8.run (q15.run i)) ≤ q10 (q15.run i)) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ (fun i => q10 (q15.run i))
            (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q11 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => q2 (q8.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
            (Rep.reidx q3 q8) q15) :); have q49 := (fun (q17 : ShelfModel.Sample → Nat.Primes) (q18 : Rep q15.stage p q17) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q17
            (@Transfer.Prog.models_empty q15.stage) q18 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i =>
            (q17 i).val) (@Transfer.Prog.models_empty q15.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (HPrime.num p) _ (fun i => Nat.cast (q17 i).val) q21 (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q25) :);
            have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (a * HPrime.num p) _ (fun i => q2 (q8.run (q15.run i)) * Nat.cast (q17 i).val) q19 (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q26) :);
            have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q27 :); have q48 := (fun (q29 : Reidx q15.stage) (q30 : ∀ (i : ShelfModel.Sample), q10 (q15.run (q29.run i)) ≤ q2 (q8.run (q15.run (q29.run i))) * Nat.cast (q17
            (q29.run i)).val) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q29.stage) (@Transfer.tr_std q29.stage ℝ 0) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ q32 _
            (@Transfer.Prog.models_push _ _ _ q4 _ a _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ b _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ q4 _ b _ (Rep.reidx q11 q15) q29)) (@Rep.reidx _ q4 _ a _ (Rep.reidx
            (Rep.reidx q3 q8) q15) q29)) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (b / a) _ (fun i => q10 (q15.run (q29.run i)) / q2 (q8.run (q15.run (q29.run i)))) (@Transfer.Prog.models_empty q29.stage) q33 :);
            have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (b / a)) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog (b / a)) _ (fun i => Real.log (q10 (q15.run (q29.run i)) / q2 (q8.run (q15.run
            (q29.run i))))) q31 q35 :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q17 (q29.run i)).val)
            (@Transfer.Prog.models_empty q29.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (HPrime.nat._proof_1 p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q29.stage)
            (@Rep.reidx _ _ _ p q17 q18 q29))) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (HPrime.num p) _ (fun i => Nat.cast (q17 (q29.run i)).val) (@Transfer.Prog.models_empty q29.stage)
            (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q38) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog (b / a)) _ (fun i =>
            Real.log (q10 (q15.run (q29.run i)) / q2 (q8.run (q15.run (q29.run i))))) (@Transfer.Prog.models_empty q29.stage) q35 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (HPrime.log p) _ (fun i => Real.log (Nat.cast
            (q17 (q29.run i)).val)) q41 q40 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q42 :); have q46 := (fun (q44 : ShelfModel.Sample) => q0 (q9 (q15.run (q29.run q44))) (q16 (q29.run q44)) (q30 q44) :);
            have q47 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q37 q43) q46 :); (Transfer.doneBase q29.stage _ q47 :) :); (Transfer.dischargeProof _ _ _ h5 _ q28 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q15.stage Type Nat.Primes) q49 :) :); (Transfer.dischargeProof _ _ _ h4 _ q14 q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q52 :) :);
            (Transfer.dischargeProof _ _ _ h3 _ q7 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q55 :)
          exact Transfer.doneClose _ _ q57); clear p a b h1 h3 h4 h5; intro a h3 b h4 p h5)
      have g := (one_le_div h3).mpr h4
      exact ⟨Real.log_nonneg g, Real.log_le_log (zero_lt_one.trans_le g)
        ((div_le_iff₀ h3).mpr (by rwa [mul_comm]))⟩
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := hlog (b / a)
     let q3 := HPrime.log p
     let q4 := q2 / q3
     let q5 := x * q4
     have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q7 := (KitParts.out o).toSettings
     have q8 := @And.left (Much 2 1 (Scale.v q7.G)) (q7.h < q7.G ∧ q7.G ≤ q7.sharp) (Settings.on_G q7)
     have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
     let q11 := Tropic.Step.two q10
     let q12 := Scale.v ρ.L
     let q13 := Tropic.Step.one q10
     have q14 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q13) (Iff.refl (¬Grow 2 (Scale.v q7.G) 1)) q8
     have q15 := @And.right (Much 2 1 (Scale.v q7.sharp)) (q7.G ≤ q7.sharp) (Settings.on_sharp q7)
     let q16 := z.toSettings
     have q17 := Tropic.Step.cmp_link q10 (Scale.v q16.sharp) q12 q13 q15 (Tropic.Step.cmp_z _ _ _ _ q14)
     let q19 := Tropic.Op.inv q10 q3
     let q24 := q7.bar
     let q25 := Scale.v q16.h
     let q26 := Tropic.Op.sub q10 q2 q3
     let q27 : (Tropic.Basis q10) := { base := 15, env := Tropic.fork q10 5 (Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q13) (Tropic.fork q10 1 (fun h => q5) fun h => q3)) (Tropic.fork q10 3 (fun h => q19) (Tropic.fork q10 4 (fun h =>
                                         q2) fun h => q4))) (Tropic.fork q10 8 (Tropic.fork q10 6 (fun h => x) (Tropic.fork q10 7 (fun h => q24) fun h => q25)) (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => Tropic.Step.cost q10 q25)
       fun h => q12) (Tropic.fork q10 11 (fun h => Tropic.Step.cost q10 q12) fun h => q26))) }
     let q29 := Scale.v (Params.d (KitParts.out o).toParams)
     let q30 := Scale.v q16.r
     let q31 := Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q12 q29) q30) q25
     have q41 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q10 q31 _ q30 (@Tropic.Mag.leftMark q10 q31 _ q25 (@Tropic.Mag.rootMark q10 q31)))
     have q45 := @Iff.mp _ (Tropic.Good q10 true true q26) (Tropic.Op.leSub q10 q2 q3) (And.right lim)
     have q46 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q10 q27 12 q26 15 rfl rfl) q45
     have q62 := Tropic.checked q10 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))))) 15 rfl rfl
     have q64 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q7.u) q24 q13) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q16))
     have q65 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q27 7 q24 15 rfl rfl) _ _ (Tropic.spot_intro q10 q27 0 q13 15 rfl rfl) (@And.right _ _ (@Settings.on_r q7)) (Tropic.Step.cmp_z _ _ _ _ q64)
       (@Tropic.Mag.rightMark q10 q31 _ q30 (@Tropic.Mag.leftMark q10 q31 _ q25 (@Tropic.Mag.rootMark q10 q31)))
     have q66 := @Iff.mp _ (¬Tropic.Cmp q10 q29 q24 q13) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))
     have q67 := Tropic.checked q10 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 15 7))))) 15 rfl rfl
     have q68 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q27 0 q13 15 rfl rfl) _ _ (Tropic.spot_intro q10 q27 7 q24 15 rfl rfl) q66 q17 _ q65 q67
     have q69 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q27 0 q13 15 rfl rfl)
     have q70 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q27 9 _ 15 rfl rfl) (@Tropic.Mag.rightMark q10 q31 _ q25 (@Tropic.Mag.rootMark q10 q31))
     have q71 := @Iff.mp _ (¬Tropic.Cmp q10 q30 q25 q13) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q7))
     have q72 := Tropic.spot_intro q10 q27 9 (Tropic.Step.cost q10 q25) 15 rfl rfl
     have q73 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q27 8 q25 15 rfl rfl) _ _ q72 (Tropic.Step.cost_lb q10 q25) (Tropic.Step.cmp_z _ _ _ _ q71) (Tropic.Mag.twoMark q10 q31)
     have q74 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q69) _ (Tropic.Mag.plus _ _ _ _ q70 _ q73)
     have q75 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q27 0 q13 15 rfl rfl) _ _ (Tropic.spot_intro q10 q27 8 q25 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q7))) q17 _ q74
       (@Tropic.checked q10 q27 _ 15 rfl rfl)
     have q77 := Tropic.spot_intro q10 q27 11 (Tropic.Step.cost q10 q12) 15 rfl rfl
     have q78 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q10 q31 _ q30 (@Tropic.Mag.leftMark q10 q31 _ q25 (@Tropic.Mag.rootMark q10 q31)))
     have q79 := Tropic.Mag.marked q10 q27 q31 q12 (Tropic.Pack.spot (Nat.pow 15 11)) q77 q78
     have q80 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q27 10 q12 15 rfl rfl) _ _ q77 (Tropic.Step.cost_lb q10 q12) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.twoMark q10 q31)
     have q81 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q69) _ (Tropic.Mag.plus _ _ _ _ q79 _ q80)
     have q82 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q27 0 q13 15 rfl rfl) _ _ (Tropic.spot_intro q10 q27 10 q12 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ (Settings.on_G q7)))) q17 _ q81
       (@Tropic.checked q10 q27 _ 15 rfl rfl)
     have q84 := fun (q1 : ¬Scale.Mod ρ.L q5) => have q23 := (fun (q18 : Tropic.Good q10 false false q3) => have q20 := (Iff.mpr (Tropic.Step.inv_good q10 q3 q19 rfl false false) q18 :); have q21 := (Tropic.Step.prod_right _ q2 _ q4
       (Tropic.Op.divRow q10 q2 q3) q20 :); (Tropic.Step.cmp_z q10 q12 q5 q13 q1 (Tropic.Step.prod_right q10 x q4 q5 rfl q21) :) :); have q28 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q10 q27 2 q3 15 rfl rfl) _ _
       (Tropic.spot_intro q10 q27 3 q19 15 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q19) q23 :); have q32 := (Tropic.Mag.ofUnit _ _ q31 _ (Tropic.Mag.negUnit _ _ _ q28) :); have q35 := (fun (q33 : Tropic.Good q10 false false q4) =>
       Tropic.Step.cmp_z q10 q12 q5 q13 q1 (Tropic.Step.prod_right q10 x q4 q5 rfl q33) :); have q36 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q27 4 q2 15 rfl rfl) _ _ (Tropic.spot_intro q10 q27 3 q19 15 rfl rfl) _ _
       (Tropic.spot_intro q10 q27 5 q4 15 rfl rfl) (Tropic.Op.divRow q10 q2 q3) q35 :); have q37 := (Tropic.Mag.plus _ _ _ _ q32 _ (Tropic.Mag.ofUnit _ _ q31 _ q36) :); have q40 := (fun (q38 : Tropic.Good q10 false false x) =>
       Tropic.Step.cmp_z q10 q12 q5 q13 q1 (Tropic.Step.prod_left q10 x q4 q5 rfl q38) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q27 6 x 15 rfl rfl) _ _ (Tropic.spot_intro q10 q27 0 q13 15 rfl rfl)
       (And.right h2) q40 q41 :); have q52 := (fun (q49 : Tropic.Good q10 true true q2) => have q50 := (Tropic.Step.prod_left q10 q2 q19 q4 (Tropic.Op.divRow q10 q2 q3) (Tropic.Step.sign_zero q10 q2 (And.left lim) q49) :);
       (Tropic.Step.cmp_z q10 q12 q5 q13 q1 (Tropic.Step.prod_right q10 x q4 q5 rfl q50) :) :); have q54 := (fun (q43 : ¬Tropic.Promo q10 true q2 q3) => have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q10 q27 2 q3 15 rfl rfl) q43 :); have q47 := (Tropic.Lin.plus q10 q27 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) q46 :);
       have q48 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q27 _ q2 _ (@Tropic.Lin.radd q10 q27 q26 _ (@Tropic.spot_intro q10 q27 12 q26 15 rfl rfl) q3 _ (Tropic.spot_intro q10 q27 2 q3 15 rfl rfl) q2 _
       (Tropic.spot_intro q10 q27 4 q2 15 rfl rfl) (@Tropic.Op.subRow q10 q2 q3))) _ q47 :); (Tropic.Lin.finish q10 q27 true q2 true (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q10 q27 4 q2 15 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))))) q48 0 (@Tropic.checked q10 q27 _ 15 rfl rfl) q52 :) :); have q55 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q54) :); have q59 := (fun
       (q56 : Tropic.Good q10 false false q2) => have q57 := (Tropic.Step.prod_left q10 q2 q19 q4 (Tropic.Op.divRow q10 q2 q3) q56 :); (Tropic.Step.cmp_z q10 q12 q5 q13 q1 (Tropic.Step.prod_right q10 x q4 q5 rfl q57) :) :);
       have q60 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q27 4 q2 15 rfl rfl) _ _ (Tropic.spot_intro q10 q27 2 q3 15 rfl rfl) q55 q59 (Tropic.Mag.twoMark q10 q31) :); have q61 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q10 q27 q31 _ (@Tropic.Mag.ofMul q10 q27 x _ (@Tropic.spot_intro q10 q27 6 x 15 rfl rfl) q4 _ (Tropic.spot_intro q10 q27 5 q4 15 rfl rfl) q5 _ (@Tropic.spot_intro q10 q27 1 q5 15 rfl rfl) rfl
       (@Tropic.Step.cmp_z q10 q12 q5 q13 q1))) _ (Tropic.Mag.plus _ _ _ _ q42 _ q60) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q27 0 q13 15 rfl rfl) _ _ (Tropic.spot_intro q10 q27 1 q5 15 rfl rfl) q1 q17 _
       (Tropic.Mag.plus _ _ _ _ q37 _ q61) q62 :); have q76 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q63 q68) q75 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q76 q82) :)
     exact Classical.byContradiction q84)
  cut_arc := by
    intro p x y a h1 h2 h3 h4 h5 b
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @DigitPage.cut_arc _ _ (@Pages.toDigitPage _ _ qi1) _ _ _ _ h1 h2 h3 h4 h5 b
     exact Sends.atHigh _ q1 (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@cut z ρ o F p y x) (@arc z ρ o F p y a b)) (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
       (@arc z ρ o F p x a b) (@cut z ρ o F p y x))))
  arc_vy := by
    intro p x A a h1 h2 h3 b
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @DigitPage.arc_vy _ _ (@Pages.toDigitPage _ _ qi1) _ _ _ _ h1 (pass F h2) h3 b
     exact Sends.atHigh _ q1 (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@arc z ρ o F p x a b) (@vy z ρ o F p x x A))
       (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@vy z ρ o F p x x A) (@arc z ρ o F p x a b))))
  arc_shift_vy := by
    intro p x y e a h1 h2 h3 h4 h5 b
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @DigitPage.arc_shift_vy _ _ (@Pages.toDigitPage _ _ qi1) _ _ _ _ _ h1 h2 h3 h4 h5 b
     have q2 := @vy z ρ o F p x y (Params.powMat z.toParams p (hnatCast e))
     have q3 := @Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Plates.vy (KitParts.out o) p x y (Params.powMat (KitParts.out o).toParams p (hnatCast e))) _ _ (@arc z ρ o F p y a b) q2
     have q4 := @Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Plates.vy (KitParts.out o) p x y (Params.powMat (KitParts.out o).toParams p (hnatCast e))) q2 (@arc z ρ o F p x a b)
     exact Sends.atHigh _ q1 (Rules.map_eq q3 q4))
  cut_shift_zero := by
    intro p x y e b h1 h2 h3 h4 h5 h6
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @DigitPage.cut_shift_zero _ _ (@Pages.toDigitPage _ _ qi1) _ _ _ _ _ h1 h2 h3 h4 h5 h6
     have q2 := @vy z ρ o F p x y (Params.powMat z.toParams p (hnatCast e))
     have q3 := @Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Plates.vy (KitParts.out o) p x y (Params.powMat (KitParts.out o).toParams p (hnatCast e))) _ _ (@cut z ρ o F p y b) q2
     have q4 := @Portal.zero z.G ρ.L (Chassis.sigX z.toChassis) (Chassis.sigX (KitParts.out o).toChassis) (Chassis.H z.toChassis) (Chassis.H (KitParts.out o).toChassis) (Sheets.Vy z.toSheets x p) (Sheets.Vy z.toSheets b p) (Sheets.Vy
       (KitParts.out o).toSheets x p) (Sheets.Vy (KitParts.out o).toSheets b p) F.tune (F.Vy x p) (F.Vy b p)
     exact Sends.atHigh _ q1 (Rules.map_eq q3 q4))
  ey_arc_surj := by
    intro s p x h1 h2 h3 h4
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @DigitPage.ey_arc_surj _ _ (@Pages.toDigitPage _ _ qi1) _ _ _ h1 h2 h3 h4
     exact Sends.atHigh _ q1 (@Rules.epi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@ey z ρ o F s p x) (@arc z ρ o F p x _ _))))
  ey_prefix_eq := by
    intro s p x b e h h1 h2 h3 h4 h5 h6 h7 h8
    (focus (suffices q00 : (Scale.Mod ρ.L h) ∧ (Scale.Mod ρ.L h) from (by
        obtain ⟨q0, q01⟩ := q00
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @DigitPage.ey_prefix_eq _ _ (@Pages.toDigitPage _ _ qi1) _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 (mod F h7) h8
        have q2 := Chassis.C._proof_2 z.toChassis
        have q3 := Chassis.C._proof_2 ((KitParts.out o).toChassis)
        have q4 := @fly z ρ o F s p Mode.canon Mode.canon (Params.vertical z.toParams p (Params.powMat z.toParams p (hnatCast e)))
        have q5 := @Portal.Maps.range _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Plates.powY (KitParts.out o) s p Mode.canon e) q4
        have q6 := Portal.Gentle.roll (@gentle_Y z ρ o F s p Mode.canon) (@Portal.top _ _ _ _ _ _ _ _ _ _) (@Tune.fix_res _ _ _ h q0)
        have q7 := @Portal.Matches.sup _ _ _ _ _ _ _ _ _ _ _ (Obj.rollIm (Plates.Y z s p Mode.canon) (Scale.res z.G h)) _ (Obj.rollIm (Plates.Y (KitParts.out o) s p Mode.canon) (Scale.res (KitParts.out o).G h)) q5 q6
        have q8 := Portal.Maps.comp (@arc z ρ o F p b (Slot.a s) (Slot.b s)) (@cut z ρ o F p x b)
        have q9 := Portal.Gentle.roll (@gentle_Vy z ρ o F b p) (@Portal.top _ _ _ _ _ _ _ _ _ _) (@Tune.fix_res _ _ _ h q01)
        have q10 := @Portal.Maps.preimage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Obj.rollIm (Sheets.Vy z.toSheets b p) (Scale.res z.G h)) (Obj.rollIm (Sheets.Vy (KitParts.out o).toSheets b p) (Scale.res (KitParts.out o).G h)) q8 q9
        have q11 := Rules.sub_eq (Portal.Maps.preimage (@ey z ρ o F s p x) q7) q10
        exact Sends.atHigh _ q1 q11); refine ⟨?_, ?_⟩))
    all_goals assumption
  prefix_le_ey := by
    intro s p x b h h1 h2 h3 h4 h5 h6 h7
    (focus (suffices q00 : (Scale.Mod ρ.L h) ∧ (Scale.Mod ρ.L h) from (by
        obtain ⟨q0, q01⟩ := q00
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @DigitPage.prefix_le_ey _ _ (@Pages.toDigitPage _ _ qi1) _ _ _ _ _ h1 h2 h3 h4 h5 (mod F h6) h7
        have q2 := Chassis.C._proof_2 z.toChassis
        have q3 := Chassis.C._proof_2 ((KitParts.out o).toChassis)
        have q4 := Portal.Maps.comp (@arc z ρ o F p b (Slot.a s) (Slot.b s)) (@cut z ρ o F p x b)
        have q5 := Portal.Gentle.roll (@gentle_Vy z ρ o F b p) (@Portal.top _ _ _ _ _ _ _ _ _ _) (@Tune.fix_res _ _ _ h q0)
        have q6 := @Portal.Maps.preimage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Obj.rollIm (Sheets.Vy z.toSheets b p) (Scale.res z.G h)) (Obj.rollIm (Sheets.Vy (KitParts.out o).toSheets b p) (Scale.res (KitParts.out o).G h)) q4 q5
        have q7 := @Portal.Maps.preimage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Obj.rollIm (Plates.Y z s p Mode.canon) (Scale.res z.G h)) (Obj.rollIm (Plates.Y (KitParts.out o) s p Mode.canon) (Scale.res (KitParts.out o).G h)) (@ey z ρ o F s p x)
          (@Portal.Gentle.roll _ _ _ _ _ _ _ _ _ _ _ _ (@gentle_Y z ρ o F s p _) _ _ _ _ (@Portal.top _ _ _ _ _ _ _ _ _ _) (@Tune.fix_res _ _ _ h q01))
        exact Sends.atHigh _ q1 (Rules.sub_le q6 q7)); refine ⟨?_, ?_⟩))
    all_goals assumption
