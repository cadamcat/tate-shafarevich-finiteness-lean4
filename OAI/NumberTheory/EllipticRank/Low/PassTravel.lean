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

theorem getFlightPage : FlightPage o.out where
  flies_zero := by
    intro s p m n
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @FlightPage.flies_zero _ _ (@Pages.toFlightPage _ _ qi1) s p m n
     exact Sends.atHigh _ q1 (@sends_flies z ρ o F s p m n 0))
  flies_add := by
    intro s p m n A B h1 h2
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @FlightPage.flies_add _ _ (@Pages.toFlightPage _ _ qi1) _ _ _ _ _ _ (Iff.mpr (@flies z ρ o F s p m n A) h1) (Iff.mpr (@flies z ρ o F s p m n B) h2)
     exact Sends.atHigh _ q1 (@sends_flies z ρ o F s p m n (A + B)))
  flies_neg := by
    intro s p m n A h1
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @FlightPage.flies_neg _ _ (@Pages.toFlightPage _ _ qi1) _ _ _ _ _ (Iff.mpr (@flies z ρ o F s p m n A) h1)
     exact Sends.atHigh _ q1 (@sends_flies z ρ o F s p m n (-A)))
  flies_mul := by
    intro s p m n o A B h1 h2
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     have q1 := @FlightPage.flies_mul _ _ (@Pages.toFlightPage _ _ qi2) _ _ _ _ _ _ _ (Iff.mpr (@flies z ρ qi1 F s p n o A) h1) (Iff.mpr (@flies z ρ qi1 F s p m n B) h2)
     have q2 := Settings.finite z.toSettings
     exact Sends.atHigh _ q1 (@sends_flies z ρ qi1 F s p m o (A * B)))
  flies_res := by
    intro s t p m n A h1 h2 h3
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @FlightPage.flies_res _ _ (@Pages.toFlightPage _ _ qi1) _ _ _ _ _ _ h1 h2 (Iff.mpr (@flies z ρ o F s p m n A) h3)
     exact Sends.atHigh _ q1 (@sends_flies z ρ o F t p m n A))
  flies_ok := by
    intro s p m n A h1
    exact @FlightPage.flies_ok false z _ s p m n A (F.flies.mpr h1)
  flies_sep := by
    intro p m n A h1 h2 h3 h4 s
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @FlightPage.flies_sep _ _ (@Pages.toFlightPage _ _ qi1) _ _ _ _ h1 h2 h3 h4 s
     exact Sends.atHigh _ q1 (@sends_flies z ρ o F s p m n A))
  flies_coherent := by
    intro p m n A h1 h2 h3 h4 s
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @FlightPage.flies_coherent _ _ (@Pages.toFlightPage _ _ qi1) _ _ _ _ h1 h2 h3 h4 s
     exact Sends.atHigh _ q1 (@sends_flies z ρ o F s p m n A))
  flies_twist := by
    intro s p m e
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @FlightPage.flies_twist _ _ (@Pages.toFlightPage _ _ qi1) s p m e
     exact @Sends.atHigh _ _ _ _ (Plates.FliesV (KitParts.out o) s p m (Mode.twist m e) (Params.powMat (KitParts.out o).toParams p e)) q1 (@sends_flies z ρ o F s p m _ _))
  sub_shape := by
    intro m n h1 h2 s p
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @FlightPage.sub_shape _ _ (@Pages.toFlightPage _ _ qi1) _ _ h1 h2 s p
     exact Sends.atHigh _ q1 (@sends_flies z ρ o F s p m n 1))
  sub_sep := by
    intro s p
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @FlightPage.sub_sep _ _ (@Pages.toFlightPage _ _ qi1) s p
     exact @Sends.atHigh _ _ _ _ (Plates.Sub (KitParts.out o) s p (Mode.twist Mode.sep (hnatCast (Params.sepBill (KitParts.out o).toParams s p))) Mode.canon) q1 (@sends_flies z ρ o F s p _ _ _))
  sub_ratio := by
    intro s p
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @FlightPage.sub_ratio _ _ (@Pages.toFlightPage _ _ qi1) s p
     exact @Sends.atHigh _ _ _ _ (Plates.Sub (KitParts.out o) s p (Mode.twist Mode.ratio (hnatCast (Params.ratioBill (KitParts.out o).toParams s))) Mode.sep) q1 (@sends_flies z ρ o F s p _ _ _))

set_option maxHeartbeats 4000000 in
theorem getHotPage (crew : Crew o.out) : HotPage o.out where
  free_Y_mass := by
    intro s p m h1 h2 h3
    (suffices q0 : Scale.Mod ρ.L (Slot.mu s) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @HotPage.free_Y_mass _ _ (@Pages.toHotPage _ _ qi1) _ _ _ h1 h2 h3
        exact Sends.atHigh _ q1 (@Rules.free _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@gentle_Y z ρ o F s p m) (@Portal.top _ _ _ _ _ _ _ _ _ _) _ _ _ _ (@fix_B z ρ o F) (@unit_mul z ρ o F _ _ (@Tune.fix_res _ _ _ _ q0)))))
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := (KitParts.out o).toParams
     let q4 := q3.toSettings
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Tropic.Step.two q6
     let q8 := Tropic.Step.one q6
     have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Scale.v ρ.L) q8) (Iff.refl (¬Grow 2 (Scale.v q4.G) 1)) (And.left (Settings.on_G q4))
     have q10 := Tropic.Step.cmp_link q6 (Scale.v q4.sharp) (Scale.v ρ.L) q8 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q9)
     let q12 := Tropic.Step.zero q6
     have q14 := fun (q11 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q12 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q6 (Slot.t s) true q11)
     let q16 := HB.ell (Slot.I s)
     have q18 := fun (q15 : Tropic.Good q6 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16) (Tropic.Op.ltNot q6 q12 q16) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q6 q16 true q15)
     have q19 := Tropic.Step.prod_nz q6 (Slot.t s) q16 (Slot.t s * Slot.ell s) rfl q14 q18
     let q20 := Params.slotCap q3
     let q21 := Params.floorWide q3
     let q22 := Scale.v (Params.d q3)
     let q23 := z.toSettings
     let q24 := Scale.v q23.h
     let q25 := Tropic.Op.sub q6 (Slot.t s) q20
     let q26 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => Slot.t s * Slot.ell s) (Tropic.fork q6 2 (fun h => Slot.t s) fun h => q16))
                                        (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q20) fun h => q20) (Tropic.fork q6 6 (fun h => q21) fun h => Tropic.Step.cost q6 q21))) (Tropic.fork q6 11 (Tropic.fork q6 9
       (Tropic.fork q6 8 (fun h => q22) fun h => Tropic.Step.cost q6 q22) (Tropic.fork q6 10 (fun h => q4.bar) fun h => q24)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 q24) fun h => Scale.v ρ.L) (Tropic.fork q6 14
       (fun h => Tropic.Step.cost q6 (Scale.v ρ.L)) (Tropic.fork q6 15 (fun h => q25) fun h => Tropic.Op.sub q6 q8 q16)))) }
     have q27 := Tropic.spot_intro q6 q26 1 (Slot.t s * Slot.ell s) 13 rfl rfl
     have q28 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Slot.t s * Slot.ell s)
     have q29 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q26 2 (Slot.t s) 13 rfl rfl) _ _ (Tropic.spot_intro q6 q26 3 q16 13 rfl rfl) _ _ q27 q28 q19
     let q30 := Scale.v q23.r
     let q31 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v ρ.L) q20) q21) q22) q30) q24
     have q32 := Tropic.Mag.leftMark q6 q31 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v ρ.L) q20) q21) q22) q30) q24 (Tropic.Mag.rootMark q6 q31)
     have q33 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q32)
     have q34 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q33)
     have q35 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q26 4 _ 13 rfl rfl) q34
     have q36 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q29) _ q35
     let q37 := Scale.v q4.u
     have q38 := @Iff.mp _ (¬Tropic.Cmp q6 q37 q20 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q3)))
     have q39 := Tropic.spot_intro q6 q26 4 (Tropic.Step.cost q6 q20) 13 rfl rfl
     have q40 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q26 5 q20 13 rfl rfl) _ _ q39 (Tropic.Step.cost_lb q6 q20) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.twoMark q6 q31)
     have q43 := @Iff.mp _ (Tropic.Good q6 true true q25) (Tropic.Op.leSub q6 (Slot.t s) q20) (@And.right _ _ (@And.right _ _ h1))
     have q44 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q6 q26 15 q25 13 rfl rfl) q43
     have q48 := fun (q41 : ¬Tropic.Promo q6 true (Slot.t s) q20) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 5 q20 13 rfl rfl) q41 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 5))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q26 _ _ _ (@Tropic.Lin.radd q6 q26 q25 _
       (@Tropic.spot_intro q6 q26 15 q25 13 rfl rfl) q20 _ (Tropic.spot_intro q6 q26 5 q20 13 rfl rfl) _ _ (Tropic.spot_intro q6 q26 2 (Slot.t s) 13 rfl rfl) (@Tropic.Op.subRow q6 _ q20))) _ q45 :);
       (Tropic.Lin.finish q6 q26 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q6 q26 2 (Slot.t s) 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 15))
          (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))))) q46 0
          (@Tropic.checked q6 q26 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q12 (Slot.t s)) (Slot.t_pos s)) :)
     have q49 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48)
     have q50 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q26 2 (Slot.t s) 13 rfl rfl) _ _ (Tropic.spot_intro q6 q26 5 q20 13 rfl rfl) q49 q14 (Tropic.Mag.twoMark q6 q31)
     have q52 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 _ _ (@Tropic.spot_intro q6 q26 16 _ 13 rfl rfl) q16 _ (Tropic.spot_intro q6 q26 3 q16 13 rfl rfl) q8 _
       (Tropic.spot_intro q6 q26 0 q8 13 rfl rfl) (@Tropic.Op.subRow q6 q8 q16)))
     have q56 := fun (q54 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q8 q16)) => @Iff.mp (q16 < 1) _ (Tropic.Op.ltNot q6 q16 q8) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q8 q16) (@Tropic.Step.sign_cover q6 _ q54))
     have q57 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q6 q26 16 _ 13 rfl rfl) (Classical.byContradiction q56)
     have q60 := fun (q51 : ¬Tropic.Cmp q6 q7 q16 q8) => have q53 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q26 0 q8 13 rfl rfl) q51 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 0))) q53 (Tropic.Pack.spot (Nat.pow 13 16)) q57 :); (Tropic.Lin.finish q6 q26 true q16 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q6 q26 3 q16 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 16)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 16)))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q58) 0
                                                                          (@Tropic.checked q6 q26 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q12 q16) (HB.ell_pos (Slot.I s))) :)
     have q61 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 3 q16 13 rfl rfl) _ _ (Tropic.spot_intro q6 q26 0 q8 13 rfl rfl) (Classical.byContradiction q60) q18 (Tropic.Mag.twoMark q6 q31)
     have q62 := Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.plus _ _ _ _ q50 _ q61)
     have q63 := Tropic.checked q6 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
     have q65 := @Iff.mp _ (¬Tropic.Cmp q6 q20 q21 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q3)))
     have q66 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q26 0 q8 13 rfl rfl)
     have q67 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q26 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 q31 _ q21 q33)
     have q68 := @Iff.mp _ (¬Tropic.Cmp q6 q37 q21 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q3)))
     have q69 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q26 6 q21 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 7 _ 13 rfl rfl) (Tropic.Step.cost_lb q6 q21) (Tropic.Step.cmp_z _ _ _ _ q68) (Tropic.Mag.twoMark q6 q31)
     have q70 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q66) _ (Tropic.Mag.plus _ _ _ _ q67 _ q69)
     have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q26 6 q21 13 rfl rfl) q65 q10 _ q70 (@Tropic.checked q6 q26 _ 13 rfl rfl)
     have q72 := @Iff.mp _ (¬Tropic.Cmp q6 q21 q22 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q3)))
     have q73 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q66) _ (@Tropic.Mag.plus q6 q26 q31 _ (@Tropic.Mag.marked q6 q26 q31 q22 _ (@Tropic.spot_intro q6 q26 9 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 q31 _ q22
       (Tropic.Mag.leftMark _ _ _ _ q32))) _ (@Tropic.Mag.weak q6 q26 q31 q7 q22 _ (Tropic.spot_intro q6 q26 8 q22 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 9 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 q22)
       (@Tropic.Step.cmp_z q6 q21 q22 q8 q72) (Tropic.Mag.twoMark q6 q31)))
     have q74 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q26 8 q22 13 rfl rfl) q72 q10 _ q73 (@Tropic.checked q6 q26 _ 13 rfl rfl)
     have q76 := @Iff.mp _ (¬Tropic.Cmp q6 q37 q4.bar q8) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q23))
     have q77 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 q26 10 _ 13 rfl rfl) _ _ (Tropic.spot_intro q6 q26 0 q8 13 rfl rfl) (@And.right _ _ (@Settings.on_r q4)) (Tropic.Step.cmp_z _ _ _ _ q76)
       (@Tropic.Mag.rightMark q6 q31 _ q30 q32)
     have q78 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q8 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 10 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q3))) q10 _ q77
       (@Tropic.checked q6 q26 _ 13 rfl rfl)
     have q79 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q26 12 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 q31 _ q24 (Tropic.Mag.rootMark q6 q31))
     have q80 := @Iff.mp _ (¬Tropic.Cmp q6 q30 q24 q8) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q4))
     have q81 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q26 11 q24 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 12 _ 13 rfl rfl) (Tropic.Step.cost_lb q6 q24) (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.twoMark q6 q31)
     have q82 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q66) _ (Tropic.Mag.plus _ _ _ _ q79 _ q81)
     have q83 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q26 11 q24 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q4))) q10 _ q82
       (@Tropic.checked q6 q26 _ 13 rfl rfl)
     have q85 := Tropic.spot_intro q6 q26 13 (Scale.v ρ.L) 13 rfl rfl
     have q86 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q66) _ (@Tropic.Mag.plus q6 q26 q31 _ (@Tropic.Mag.marked q6 q26 q31 _ _ (@Tropic.spot_intro q6 q26 14 _ 13 rfl rfl) (@Tropic.Mag.leftMark q6 q31 _ q20
       (Tropic.Mag.leftMark _ _ _ _ q33))) _ (@Tropic.Mag.weak q6 q26 q31 q7 _ _ q85 _ _ (@Tropic.spot_intro q6 q26 14 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q6 q31)))
     have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q8 13 rfl rfl) _ _ q85 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ (Settings.on_G q4)))) q10 _ q86 (@Tropic.checked q6 q26 _ 13 rfl rfl)
     have q89 := fun (q1 : ¬Scale.Mod ρ.L (Slot.mu s)) => have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q8 13 rfl rfl) _ _ q27 q1 q10 _ (Tropic.Mag.plus _ _ _ _ q36 _ q62) q63 :);
       have q75 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q64 q71) q74 :); have q84 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q75 q78) q83 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q84 q87) :)
     exact Classical.byContradiction q89)
  resY_self := by
    intro s p m h1 h2 h3
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @HotPage.resY_self _ _ (@Pages.toHotPage _ _ qi1) _ _ _ h1 h2 h3
     exact Sends.atHigh _ q1 (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@resY z ρ o F s s p m) (@Portal.id _ _ _ _ _ _ _ _ _ _)))
  resY_comp := by
    intro s t p m u h1 h2 h3 h4 h5
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @HotPage.resY_comp _ _ (@Pages.toHotPage _ _ qi1) _ _ _ _ _ h1 h2 h3 h4 h5
     exact Sends.atHigh _ q1 (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@resY z ρ o F t u p m) (@resY z ρ o F s t p m)) (@resY z ρ o F s u p m)))
  resY_surj_canon := by
    intro s t p h1 h2 h3
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @HotPage.resY_surj_canon _ _ (@Pages.toHotPage _ _ qi1) _ _ _ h1 h2 h3
     exact Sends.atHigh _ q1 (@Rules.epi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@resY z ρ o F s t p _)))
  resY_surj_thick := by
    intro s t p m h1 h2 h3 h4 h5
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @HotPage.resY_surj_thick _ _ (@Pages.toHotPage _ _ qi1) _ _ _ _ h1 h2 h3 h4 h5
     exact Sends.atHigh _ q1 (@Rules.epi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@resY z ρ o F s t p m)))
  resY_ey := by
    intro s t p x h1 h2 h3 h4
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @HotPage.resY_ey _ _ (@Pages.toHotPage _ _ qi1) _ _ _ _ h1 h2 h3 h4
     exact Sends.atHigh _ q1 (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@resY z ρ o F s t p _) (@ey z ρ o F s p x)) (@ey z ρ o F t p x)))
  radY_on := by
    intro s p m h1 h2 h3
    (focus (suffices q00 : (∀ (b : NSA.Obj.El (fixed ℝ)), Portal.Maps (F.Y s p m) (F.Y s p m) (Plates.radY z s p m b) (Plates.radY (KitParts.out o) s p m b)) ∧ (@Legal (@RadialView ρ.L (Chassis.sigX (KitParts.out o).toChassis) (Chassis.H
              (KitParts.out o).toChassis) (Plates.Y (KitParts.out o) s p m)) (@Space.hom (internalSpace Dyn) ((Chassis.H (KitParts.out o).toChassis).zoneSpace)) _ (Plates.radY (KitParts.out o) s p m)) from (by
        obtain ⟨q0, q01⟩ := q00
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @HotPage.radY_on _ _ (@Pages.toHotPage _ _ qi1) _ _ _ h1 h2 h3
        exact Sends.atHigh _ q1 (@sends_on _ _ _ _ _ _ _ _ _ _ _ _ _ _ q0 q01)); refine ⟨?_, ?_⟩))
    · intro; (set_option backward.isDefEq.respectTransparency false in
              rename_i qi1
              exact @radY z ρ o F s p m qi1)
    · exact fun I => Plot.app (Plot.app (Plot.app (Plates.legal_radY (KitParts.out o) I) (legal_auto s I)) (legal_auto p I)) (legal_auto m I)
  resY_radY := by
    intro s t p m h1 h2 h3 h4 a
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @HotPage.resY_radY _ _ (@Pages.toHotPage _ _ qi1) _ _ _ _ h1 h2 h3 h4 a
     exact Sends.atHigh _ q1 (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@resY z ρ o F s t p m) (@radY z ρ o F s p m a))
       (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@radY z ρ o F t p m a) (@resY z ρ o F s t p m))))
  radY_rank_mass := by
    intro s p m a b h1 h2 h3 h4
    (suffices q0 : Scale.Mod ρ.L (Slot.muOn s a b) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @HotPage.radY_rank_mass _ _ (@Pages.toHotPage _ _ qi1) _ _ _ _ _ h1 h2 h3 h4
        have q2 := @Portal.Maps.range _ _ _ _ _ _ _ _ _ _ _ _ _ (RadialView.slice (Plates.radY z s p m) a b) (RadialView.slice (Plates.radY (KitParts.out o) s p m) a b) (@Portal.Maps.sub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (@radY z ρ o F s p m b) (@radY z ρ o F s p m a))
        have q3 := Rules.span_eq (Portal.Matches.dim q2) (@Tune.Fix.times _ _ _ _ _ _ _ (@fix_B z ρ o F) (@unit_mul z ρ o F _ _ (@Tune.fix_res _ _ _ _ q0)))
        exact Sends.atHigh _ q1 q3))
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Slot.muOn s a b
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 := (KitParts.out o).toParams
     let q5 := q4.toSettings
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Tropic.Step.two q7
     let q9 := Scale.v ρ.L
     let q10 := Tropic.Step.one q7
     have q11 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q10) (Iff.refl (¬Grow 2 (Scale.v q5.G) 1)) (And.left (Settings.on_G q5))
     have q12 := Tropic.Step.cmp_link q7 (Scale.v q5.sharp) q9 q10 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q11)
     let q14 := Tropic.Step.zero q7
     have q16 := fun (q13 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q14 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q7 (Slot.t s) true q13)
     let q18 := HB.ell (Slot.I s)
     have q20 := fun (q17 : Tropic.Good q7 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 q14 q18) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q7 q18 true q17)
     let q21 := Slot.t s * Slot.ell s
     have q22 := Tropic.Step.prod_nz q7 (Slot.t s) q18 q21 rfl q16 q20
     let q23 := Params.slotCap q4
     let q24 := |q2|
     let q25 := Tropic.Op.sub q7 q24 q21
     let q26 := Params.floorWide q4
     let q27 := Scale.v (Params.d q4)
     let q28 := z.toSettings
     let q29 := Scale.v q28.h
     let q30 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
     let q31 := Tropic.Op.sub q7 q30 (HPrime.log p)
     let q32 := Tropic.Op.neg q7 q2
     let q33 := Tropic.Op.sub q7 q24 q32
     let q34 := Tropic.Op.sub q7 (Slot.t s) q23
     let q35 := Scale.v q28.r
     let q36 := Tropic.Op.sub q7 2 q35
     let q37 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 15 (Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q2) (Tropic.fork q7 2 (fun h => Slot.t s) fun h => q18))
                                        (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q21) fun h => Tropic.Step.cost q7 q23) (Tropic.fork q7 6 (fun h => q23) fun h => HPrime.log p))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8
                                        (fun h => q25) fun h => q26) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q26) fun h => q27)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Step.cost q7 q27) fun h => q5.bar)
                                        (Tropic.fork q7 14 (fun h => q29) fun h => Tropic.Step.cost q7 q29)))) (Tropic.fork q7 23 (Tropic.fork q7 19 (Tropic.fork q7 17 (Tropic.fork q7 16 (fun h => q9) fun h => Tropic.Step.cost q7 q9)
       (Tropic.fork q7 18 (fun h => Tropic.Op.sub q7 q10 q18) fun h => Tropic.Op.inv q7 2)) (Tropic.fork q7 21 (Tropic.fork q7 20 (fun h => q30) fun h => q31) (Tropic.fork q7 22 (fun h => q32) fun h => q14))) (Tropic.fork q7 27
       (Tropic.fork q7 25 (Tropic.fork q7 24 (fun h => q33) fun h => q24) (Tropic.fork q7 26 (fun h => Tropic.Op.sub q7 q24 q2) fun h => q34)) (Tropic.fork q7 29 (Tropic.fork q7 28 (fun h => Tropic.Step.cost q7 q35) fun h => q35)
       (Tropic.fork q7 30 (fun h => 2) fun h => q36)))) }
     have q38 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q37 2 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 3 q18 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 4 q21 23 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q21) q22
     let q39 := Scale.v q5.u
     let q40 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q9 q23) q26) q27) q35) q29) q39
     have q41 := Tropic.Mag.leftMark q7 q40 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q9 q23) q26) q27) q35) q29) q39 (Tropic.Mag.rootMark q7 q40)
     have q42 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q41)
     have q43 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q42)
     have q44 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q37 5 _ 23 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q43)
     have q45 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q38) _ q44
     have q46 := @Iff.mp _ (¬Tropic.Cmp q7 q39 q23 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q4)))
     have q47 := Tropic.spot_intro q7 q37 5 (Tropic.Step.cost q7 q23) 23 rfl rfl
     have q48 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q37 6 q23 23 rfl rfl) _ _ q47 (Tropic.Step.cost_lb q7 q23) (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.twoMark q7 q40)
     have q49 := Tropic.spot_intro q7 q37 7 (HPrime.log p) 23 rfl rfl
     have q51 := Tropic.spot_intro q7 q37 19 (Tropic.Op.inv q7 2) 23 rfl rfl
     have q52 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
     have q53 := Tropic.Lin.rscale _ _ _ _ q51 _ _ (Tropic.spot_intro q7 q37 0 q10 23 rfl rfl) _ _ q52
     have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q37 _ (@Tropic.Lin.radd q7 q37 _ _ (@Tropic.spot_intro q7 q37 18 _ 23 rfl rfl) q18 _ (Tropic.spot_intro q7 q37 3 q18 23 rfl rfl) q10 _
       (Tropic.spot_intro q7 q37 0 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q18))) _ q53
     have q55 := Tropic.Op.scaleMul _ _ _ q30 _ _ (Tropic.Op.divRow q7 q10 2) (Tropic.Op.oneRow q7)
     have q56 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q37 20 q30 23 rfl rfl) _ _ q51 _ _ q55
     have q57 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q56 2) _ (@Tropic.Lin.rzTimes q7 q37 _ (@Tropic.Lin.radd q7 q37 q31 _ (@Tropic.spot_intro q7 q37 21 q31 23 rfl rfl) _ _ q49 q30 _
       (Tropic.spot_intro q7 q37 20 q30 23 rfl rfl) (@Tropic.Op.subRow q7 q30 _)) 2)
     have q58 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q54 _ q57)
     have q62 := fun (q60 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q10 q18)) => @Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q7 q18 q10) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q10 q18) (@Tropic.Step.sign_cover q7 _ q60))
     have q63 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q7 q37 18 _ 23 rfl rfl) (Classical.byContradiction q62)
     have q64 := @Iff.mp _ (Tropic.Good q7 true true q31) (Tropic.Op.leSub q7 q30 (HPrime.log p)) (And.left (HPrime.log_bounds p))
     have q65 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q7 q37 21 q31 23 rfl rfl) q64
     have q66 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))) q65 2
     have q67 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 18)) q63 _ q66
     have q70 := fun (q50 : ¬Tropic.Promo q7 true q18 (HPrime.log p)) => have q59 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q49 q50) 2 :);
       have q68 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q58 _ q59) _ q67 :); (Tropic.Lin.finish q7 q37 true q18 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q7 q37 3 q18 23 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18))
                                                                                                 (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                 (Tropic.Pack.spot (Nat.pow 23 19)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 1)))) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                 (Tropic.Pack.spot (Nat.pow 23 19)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 21))
                                                                                                 (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20)))) 2))) (Tropic.Pack.times (Tropic.Pack.swap
                                                                                                 (Tropic.Pack.spot (Nat.pow 23 7))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.times (Tropic.Pack.swap
                                                                                                 (Tropic.Pack.spot (Nat.pow 23 21))) 2))) q68 0 (@Tropic.checked q7 q37 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q14 q18) (HB.ell_pos
       (Slot.I s))) :)
     have q71 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q70)
     have q72 := Tropic.Mag.weak _ _ _ _ _ _ q49 _ _ (Tropic.spot_intro q7 q37 0 q10 23 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q5 p) h2) (Tropic.Step.cmp_link _ q8 _ _ q71 q20) (@Tropic.Mag.rightMark q7 q40 _ q39
       (Tropic.Mag.rootMark q7 q40))
     have q73 := Tropic.Mag.plus _ _ _ _ q45 _ (Tropic.Mag.plus _ _ _ _ q48 _ q72)
     have q74 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q37 3 q18 23 rfl rfl) _ _ q49 q71 q20 (Tropic.Mag.twoMark q7 q40)
     have q76 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q37 24 q33 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 22 q32 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 25 q24 23 rfl rfl) (Tropic.Op.subRow q7 q24 q32)
     have q77 := Tropic.Lin.rzPlus _ _ _ q76 _ (@Tropic.Lin.rzNeg q7 q37 _ (@Tropic.Lin.radd q7 q37 q25 _ (Tropic.spot_intro q7 q37 8 q25 23 rfl rfl) q21 _ (Tropic.spot_intro q7 q37 4 q21 23 rfl rfl) q24 _
       (Tropic.spot_intro q7 q37 25 q24 23 rfl rfl) (@Tropic.Op.subRow q7 q24 q21)))
     have q78 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q37 _ (@Tropic.Lin.radd q7 q37 q32 _ (@Tropic.spot_intro q7 q37 22 q32 23 rfl rfl) q2 _ (Tropic.spot_intro q7 q37 1 q2 23 rfl rfl) q14 _
       (@Tropic.spot_intro q7 q37 23 q14 23 rfl rfl) (@Tropic.Op.negRow q7 q2))) _ q77
     have q79 := Tropic.Lin.ofGood _ _ false q2 true _ _ (Tropic.spot_intro q7 q37 23 q14 23 rfl rfl) rfl
     have q80 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q78) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 23))) q79
     let q82 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q9 q35) q29) q23) q26) q27
     have q83 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q82)
     have q84 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q83)
     have q85 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q84)
     have q86 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q37 28 _ 23 rfl rfl) q85
     have q88 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q37 30 2 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 0 q10 23 rfl rfl) _ _ (Tropic.Op.castRow q7 2)
     have q89 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q37 _ (@Tropic.Lin.radd q7 q37 _ _ (@Tropic.spot_intro q7 q37 18 _ 23 rfl rfl) q18 _ (Tropic.spot_intro q7 q37 3 q18 23 rfl rfl) q10 _
       (Tropic.spot_intro q7 q37 0 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q18))) 2
     have q90 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q37 31 q36 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 29 q35 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 30 2 23 rfl rfl) (Tropic.Op.subRow q7 2 q35)
     have q91 := Tropic.Lin.rzPlus _ _ _ q88 _ (Tropic.Lin.rzPlus _ _ _ q89 _ q90)
     have q94 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 18)) q63 2
     have q95 := @Iff.mp _ (Tropic.Good q7 true true q36) (Tropic.Op.leSub q7 2 q35) (@Scale.two_le _)
     have q96 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q7 q37 31 q36 23 rfl rfl) q95
     have q97 := Tropic.Lin.plus q7 q37 true q18 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 18)) 2) q94 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 31))) q96
     have q99 := fun (q87 : ¬Tropic.Promo q7 true q18 q35) => have q92 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q37 29 q35 23 rfl rfl) q87 :); have q93 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q91)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 29))) q92 :); (Tropic.Lin.finish q7 q37 true q18 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q7 q37 3 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 30)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2))) (Tropic.Pack.plus
                                                                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 23 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 31)) (Tropic.Pack.spot (Nat.pow 23 29))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 23 30)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 29)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 18)) 2)
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 31))))) (Tropic.Lin.plus _ _ _ _ _ q93 _ q97) 1 (@Tropic.checked q7 q37 _ 23 rfl rfl) (@Iff.mp _ _
       (Tropic.Op.ltNot q7 q14 q18) (HB.ell_pos (Slot.I s))) :)
     have q100 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q99)
     have q101 := Tropic.spot_intro q7 q37 28 (Tropic.Step.cost q7 q35) 23 rfl rfl
     have q102 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q37 29 q35 23 rfl rfl) _ _ q101 (Tropic.Step.cost_lb q7 q35) (Tropic.Step.cmp_link _ q8 _ _ q100 q20) (Tropic.Mag.twoMark q7 q82)
     have q103 := Tropic.Mag.marked _ _ _ _ _ q47 (@Tropic.Mag.rightMark q7 q82 _ q23 (Tropic.Mag.leftMark _ _ _ _ q83))
     have q104 := Tropic.Mag.plus _ _ _ _ q86 _ (Tropic.Mag.plus _ _ _ _ q102 _ q103)
     have q105 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q37 _ _ (@Tropic.Mag.ofUnit q7 q37 _ _ (@Tropic.Mag.ofOne q7 q37 _ (Tropic.spot_intro q7 q37 0 q10 23 rfl rfl))) _ (@Tropic.Mag.ofUnit q7 q37 _ _ q38)) _ q104
     have q108 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q37 22 q32 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 1 q2 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 23 q14 23 rfl rfl) (Tropic.Op.negRow q7 q2)
     have q109 := Tropic.Lin.rzPlus _ _ _ q108 _ (@Tropic.Lin.rzNeg q7 q37 _ (@Tropic.Lin.radd q7 q37 _ _ (@Tropic.spot_intro q7 q37 26 _ 23 rfl rfl) q2 _ (Tropic.spot_intro q7 q37 1 q2 23 rfl rfl) q24 _
       (Tropic.spot_intro q7 q37 25 q24 23 rfl rfl) (@Tropic.Op.subRow q7 q24 q2)))
     have q110 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q37 _ q76) _ (@Tropic.Lin.rzTimes q7 q37 _ (@Tropic.Lin.radd q7 q37 q25 _ (Tropic.spot_intro q7 q37 8 q25 23 rfl rfl) q21 _ (Tropic.spot_intro q7 q37 4 q21 23 rfl rfl) q24 _
       (Tropic.spot_intro q7 q37 25 q24 23 rfl rfl) (@Tropic.Op.subRow q7 q24 q21)) 2)
     have q111 := Tropic.Lin.ofZero _ _ true q33 _ (Tropic.Lin.rzPlus _ _ _ q109 _ q110)
     have q112 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q14)
     have q113 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro q7 q37 23 q14 23 rfl rfl) q112
     have q114 := Tropic.Lin.plus _ _ _ _ _ q111 (Tropic.Pack.spot (Nat.pow 23 23)) q113
     have q117 := @Iff.mp (q24 ≤ Slot.mu s) (Tropic.Good q7 true true q25) (Tropic.Op.leSub q7 q24 q21) (Slot.abs_muOn s a b)
     have q118 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro q7 q37 8 q25 23 rfl rfl) q117
     have q119 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q118 2
     have q120 := Tropic.Lin.ofGood _ _ true q33 false _ _ (@Tropic.spot_intro q7 q37 26 _ 23 rfl rfl) (Tropic.Op.maxX q7 q2 q32)
     have q132 := @Iff.mp _ (Tropic.Good q7 true true q34) (Tropic.Op.leSub q7 (Slot.t s) q23) (@And.right _ _ (@And.right _ _ h1))
     have q133 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q7 q37 27 q34 23 rfl rfl) q132
     have q137 := fun (q130 : ¬Tropic.Promo q7 true (Slot.t s) q23) => have q131 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q37 6 q23 23 rfl rfl) q130 :); have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 6))) q131 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 27))) q133 :); have q135 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q37 _ _ _ (@Tropic.Lin.radd q7 q37 q34 _
       (@Tropic.spot_intro q7 q37 27 q34 23 rfl rfl) q23 _ (Tropic.spot_intro q7 q37 6 q23 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 2 (Slot.t s) 23 rfl rfl) (@Tropic.Op.subRow q7 _ q23))) _ q134 :);
       (Tropic.Lin.finish q7 q37 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q7 q37 2 (Slot.t s) 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 27))
          (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 27))))) q135 0
          (@Tropic.checked q7 q37 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q14 (Slot.t s)) (Slot.t_pos s)) :)
     have q138 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q137)
     have q139 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q37 2 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 6 q23 23 rfl rfl) q138 q16 (Tropic.Mag.twoMark q7 q82)
     have q143 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q37 0 q10 23 rfl rfl)
     have q144 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q37 15 _ 23 rfl rfl) (@Tropic.Mag.rightMark q7 q82 _ q29 q84)
     have q145 := @Iff.mp _ (¬Tropic.Cmp q7 q35 q29 q10) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q5))
     have q146 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q37 14 q29 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q37 15 _ 23 rfl rfl) (Tropic.Step.cost_lb q7 q29) (Tropic.Step.cmp_z _ _ _ _ q145) (Tropic.Mag.twoMark q7 q82)
     have q147 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q82 _ q143) _ (Tropic.Mag.plus _ _ _ _ q144 _ q146)
     have q148 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q37 0 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 14 q29 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q5))) q12 _ q147
       (@Tropic.checked q7 q37 _ 23 rfl rfl)
     have q149 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q82 _ q143) _ (@Tropic.Mag.plus q7 q37 q82 _ (@Tropic.Mag.marked q7 q37 q82 q9 _ (@Tropic.spot_intro q7 q37 17 _ 23 rfl rfl) (@Tropic.Mag.leftMark q7 q82 q9 q35
       (Tropic.Mag.leftMark _ _ _ _ q84))) _ (@Tropic.Mag.weak q7 q37 q82 q8 q9 _ (Tropic.spot_intro q7 q37 16 q9 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q37 17 _ 23 rfl rfl) (@Tropic.Step.cost_lb q7 q9) (Tropic.Step.cmp_z _ _ _ _ q11)
       (Tropic.Mag.twoMark q7 q82)))
     have q150 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q37 0 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 16 q9 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ (Settings.on_G q5)))) q12 _ q149
       (@Tropic.checked q7 q37 _ 23 rfl rfl)
     have q152 := @Iff.mp _ (¬Tropic.Cmp q7 q23 q26 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q4)))
     have q153 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q37 10 _ 23 rfl rfl) (@Tropic.Mag.rightMark q7 q82 _ q26 q83)
     have q154 := @Iff.mp _ (¬Tropic.Cmp q7 q39 q26 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q4)))
     have q155 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q37 9 q26 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q37 10 _ 23 rfl rfl) (Tropic.Step.cost_lb q7 q26) (Tropic.Step.cmp_z _ _ _ _ q154) (Tropic.Mag.twoMark q7 q82)
     have q156 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q82 _ q143) _ (Tropic.Mag.plus _ _ _ _ q153 _ q155)
     have q157 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q37 0 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 9 q26 23 rfl rfl) q152 q12 _ q156 (@Tropic.checked q7 q37 _ 23 rfl rfl)
     have q158 := @Iff.mp _ (¬Tropic.Cmp q7 q26 q27 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q4)))
     have q159 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q82 _ q143) _ (@Tropic.Mag.plus q7 q37 q82 _ (@Tropic.Mag.marked q7 q37 q82 q27 _ (@Tropic.spot_intro q7 q37 12 _ 23 rfl rfl) (@Tropic.Mag.rightMark q7 q82 _ q27
       (Tropic.Mag.rootMark q7 q82))) _ (@Tropic.Mag.weak q7 q37 q82 q8 q27 _ (Tropic.spot_intro q7 q37 11 q27 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q37 12 _ 23 rfl rfl) (@Tropic.Step.cost_lb q7 q27)
       (@Tropic.Step.cmp_z q7 q26 q27 q10 q158) (Tropic.Mag.twoMark q7 q82)))
     have q160 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q37 0 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 11 q27 23 rfl rfl) q158 q12 _ q159 (@Tropic.checked q7 q37 _ 23 rfl rfl)
     have q162 := @Iff.mp _ (¬Tropic.Cmp q7 q39 q5.bar q10) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q28))
     have q163 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 q37 13 _ 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 0 q10 23 rfl rfl) (@And.right _ _ (@Settings.on_r q5)) (Tropic.Step.cmp_z _ _ _ _ q162) q85
     have q164 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q37 0 q10 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q37 13 _ 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q4))) q12 _ q163
       (@Tropic.checked q7 q37 _ 23 rfl rfl)
     have q171 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q143) _ (@Tropic.Mag.plus q7 q37 q40 _ (@Tropic.Mag.marked q7 q37 q40 q26 _ (@Tropic.spot_intro q7 q37 10 _ 23 rfl rfl) (@Tropic.Mag.rightMark q7 q40 _ q26
       (Tropic.Mag.leftMark _ _ _ _ q42))) _ (@Tropic.Mag.weak q7 q37 q40 q8 q26 _ (Tropic.spot_intro q7 q37 9 q26 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q37 10 _ 23 rfl rfl) (Tropic.Step.cost_lb q7 q26) (Tropic.Step.cmp_z _ _ _ _ q154)
       (Tropic.Mag.twoMark q7 q40)))
     have q172 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q37 0 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 9 q26 23 rfl rfl) q152 q12 _ q171 (@Tropic.checked q7 q37 _ 23 rfl rfl)
     have q173 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q143) _ (@Tropic.Mag.plus q7 q37 q40 _ (@Tropic.Mag.marked q7 q37 q40 q27 _ (@Tropic.spot_intro q7 q37 12 _ 23 rfl rfl) (@Tropic.Mag.rightMark q7 q40 _ q27 q42)) _
       (@Tropic.Mag.weak q7 q37 q40 q8 q27 _ (Tropic.spot_intro q7 q37 11 q27 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q37 12 _ 23 rfl rfl) (@Tropic.Step.cost_lb q7 q27) (@Tropic.Step.cmp_z q7 q26 q27 q10 q158) (Tropic.Mag.twoMark q7 q40)))
     have q174 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q37 0 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 11 q27 23 rfl rfl) q158 q12 _ q173 (@Tropic.checked q7 q37 _ 23 rfl rfl)
     have q176 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q37 0 q10 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q37 13 _ 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q4))) q12 _
       (@Tropic.Mag.weak q7 q37 q40 q35 _ _ (@Tropic.spot_intro q7 q37 13 _ 23 rfl rfl) q10 _ (Tropic.spot_intro q7 q37 0 q10 23 rfl rfl) (@And.right _ _ (@Settings.on_r q5)) (Tropic.Step.cmp_z _ _ _ _ q162)
       (@Tropic.Mag.rightMark q7 q40 _ q35 (Tropic.Mag.leftMark _ _ _ _ q41))) (@Tropic.checked q7 q37 _ 23 rfl rfl)
     have q177 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q143) _ (@Tropic.Mag.plus q7 q37 q40 _ (@Tropic.Mag.marked q7 q37 q40 q29 _ (@Tropic.spot_intro q7 q37 15 _ 23 rfl rfl) (@Tropic.Mag.rightMark q7 q40 _ q29 q41)) _
       (@Tropic.Mag.weak q7 q37 q40 q8 q29 _ (Tropic.spot_intro q7 q37 14 q29 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q37 15 _ 23 rfl rfl) (Tropic.Step.cost_lb q7 q29) (Tropic.Step.cmp_z _ _ _ _ q145) (Tropic.Mag.twoMark q7 q40)))
     have q178 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q37 0 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 14 q29 23 rfl rfl) q145 q12 _ q177 (@Tropic.checked q7 q37 _ 23 rfl rfl)
     have q180 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q143) _ (@Tropic.Mag.plus q7 q37 q40 _ (@Tropic.Mag.marked q7 q37 q40 q9 _ (@Tropic.spot_intro q7 q37 17 _ 23 rfl rfl) (@Tropic.Mag.leftMark q7 q40 q9 q23 q43)) _
       (@Tropic.Mag.weak q7 q37 q40 q8 q9 _ (Tropic.spot_intro q7 q37 16 q9 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q37 17 _ 23 rfl rfl) (@Tropic.Step.cost_lb q7 q9) (Tropic.Step.cmp_z _ _ _ _ q11) (Tropic.Mag.twoMark q7 q40)))
     have q181 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q37 0 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 16 q9 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ (Settings.on_G q5)))) q12 _ q180
       (@Tropic.checked q7 q37 _ 23 rfl rfl)
     have q182 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q37 0 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 11 q27 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q4))) q12 _ q173
       (@Tropic.checked q7 q37 _ 23 rfl rfl)
     have q192 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q37 2 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 6 q23 23 rfl rfl) q138 q16 (Tropic.Mag.twoMark q7 q40)
     have q194 := Tropic.Lin.ofGood _ _ true q25 false _ _ (Tropic.spot_intro q7 q37 24 q33 23 rfl rfl) (Tropic.Op.maxY q7 q2 q32)
     have q198 := Tropic.Lin.ofGood _ _ true q25 false _ _ (@Tropic.spot_intro q7 q37 26 _ 23 rfl rfl) (Tropic.Op.maxX q7 q2 q32)
     have q200 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q7 q37 23 q14 23 rfl rfl) q112
     have q201 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q37 _ q25 _ (Tropic.Lin.rzPlus _ _ _ q109 _ q110)) (Tropic.Pack.spot (Nat.pow 23 23)) q200
     have q210 := Tropic.checked q7 q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))))) 23 rfl rfl
     have q215 := fun (q1 : ¬Scale.Mod ρ.L q2) => have q166 := (fun (q81 : Tropic.Cmp q7 q8 q2 q33) => have q106 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q37 1 q2 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 24 q33 23 rfl rfl) q81
       (Tropic.Step.cmp_z q7 q9 q2 q10 q1) (Tropic.Mag.twoMark q7 q82) :); have q125 := (fun (q122 : Tropic.Good q7 true true q33) => have q123 := (Tropic.Step.sign_zero _ q33 (Tropic.Op.maxY q7 q2 q32) q122 :);
       (Tropic.Step.cmp_link _ _ _ _ q81 (Tropic.Step.cmp_z q7 q9 q2 q10 q1) q123 :) :); have q127 := (fun (q107 : ¬Tropic.Cmp q7 q8 q33 q21) => have q115 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q7 q37 4 q21 23 rfl rfl) q107 :); have q116 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q115 2 :); have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 23 26)) q120 _ (Tropic.Lin.plus _ _ _ _ _ q116 _ q119) :); (Tropic.Lin.finish q7 q37 true q33 true (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.spot_intro q7 q37 24 q33 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 22)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 23)))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 26)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.Pack.spot (Nat.pow 23 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot
       (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25)))) 2))) (Tropic.Pack.spot (Nat.pow 23 23))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 26)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 4))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q114 _ q121) 0 (@Tropic.checked q7 q37 _ 23 rfl rfl) q125 :) :);
       have q128 := (Tropic.Step.cmp_link _ _ _ _ q81 (Tropic.Step.cmp_z q7 q9 q2 q10 q1) :); have q129 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q37 24 q33 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 4 q21 23 rfl rfl)
       (Classical.byContradiction q127) q128 (Tropic.Mag.twoMark q7 q82) :); have q140 := (Tropic.Mag.plus _ _ _ _ q106 _ (Tropic.Mag.plus _ _ _ _ q129 _ q139) :); have q141 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q37 q82 _
       (@Tropic.Mag.weak q7 q37 q82 q8 q23 _ (Tropic.spot_intro q7 q37 6 q23 23 rfl rfl) _ _ q47 (Tropic.Step.cost_lb q7 q23) (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.twoMark q7 q82)) _ (@Tropic.Mag.weak q7 q37 q82 q8 q18 _
       (Tropic.spot_intro q7 q37 3 q18 23 rfl rfl) q35 _ (Tropic.spot_intro q7 q37 29 q35 23 rfl rfl) q100 q20 (Tropic.Mag.twoMark q7 q82))) _ q140 :); have q142 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q37 0 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 1 q2 23 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q105 _ q141) (@Tropic.checked q7 q37 _ 23 rfl rfl) :); have q151 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q142 q148) q150 :); have q161 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q151 q157) q160 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q161 q164) :) :);
       have q167 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q37 24 q33 23 rfl rfl) q166 :); have q184 := (fun (q168 : Tropic.Cmp q7 q8 q2 q21) => have q169 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q37 q40 _
       (Tropic.Mag.ofUnit _ _ q40 _ q38) _ (@Tropic.Mag.plus q7 q37 q40 _ q44 _ q48)) _ (@Tropic.Mag.plus q7 q37 q40 _ (@Tropic.Mag.plus q7 q37 q40 _ q72 _ q74) _ (@Tropic.Mag.plus q7 q37 q40 _ (@Tropic.Mag.weak q7 q37 q40 q8 q2 _
       (Tropic.spot_intro q7 q37 1 q2 23 rfl rfl) q21 _ (Tropic.spot_intro q7 q37 4 q21 23 rfl rfl) q168 (Tropic.Step.cmp_z q7 q9 q2 q10 q1) (Tropic.Mag.twoMark q7 q40)) _ (@Tropic.Mag.weak q7 q37 q40 q8 _ _ (Tropic.spot_intro q7 q37 2
       (Slot.t s) 23 rfl rfl) q23 _ (Tropic.spot_intro q7 q37 6 q23 23 rfl rfl) q138 q16 (Tropic.Mag.twoMark q7 q40)))) :); have q170 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q37 0 q10 23 rfl rfl) _ _
       (Tropic.spot_intro q7 q37 1 q2 23 rfl rfl) q1 q12 _ q169 (@Tropic.checked q7 q37 _ 23 rfl rfl) :); have q175 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q170 q172) q174 :); have q179 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q175 q176) q178 :); have q183 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q179 q181) q182 :); (Tropic.Mag.finish _ _ q183 :) :); have q185 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q7 q37 4 q21 23 rfl rfl) q184 :); have q190 := (fun (q75 : ¬Tropic.Cmp q7 q8 q2 q25) => have q186 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q37 8 q25 23 rfl rfl) q75 :);
       have q187 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 4)) q185 (Tropic.Pack.spot (Nat.pow 23 8)) q186 :); have q188 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24))) q167 _ q187 :);
       (Tropic.Lin.finish q7 q37 false q2 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q7 q37 1 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 22)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.Pack.spot
       (Nat.pow 23 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 25))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 23)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot
       (Nat.pow 23 8))))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q188) 0 (@Tropic.checked q7 q37 _ 23 rfl rfl) (Tropic.Step.cmp_z q7 q9 q2 q10 q1) :) :); have q191 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q37 1 q2 23 rfl rfl) _ _
       (Tropic.spot_intro q7 q37 8 q25 23 rfl rfl) (Classical.byContradiction q190) (Tropic.Step.cmp_z q7 q9 q2 q10 q1) (Tropic.Mag.twoMark q7 q40) :); have q204 := (fun (q202 : Tropic.Good q7 true false q25) => Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q190) (Tropic.Step.cmp_z q7 q9 q2 q10 q1) (Tropic.Step.sign_zero _ _ q202 q117) :); have q206 := (fun (q193 : ¬Tropic.Cmp q7 q8 q25 q21) => have q195 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q7 q37 4 q21 23 rfl rfl) q193 :); have q196 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q195 2 :); have q197 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 23 24)) q194 _ q196 :); have q199 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 26)) q198 _ q197 :); (Tropic.Lin.finish q7 q37 true q25 false (Tropic.Pack.spot (Nat.pow 23 8))
       (Tropic.spot_intro q7 q37 8 q25 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 22)) (Tropic.Pack.spot (Nat.pow 23 1)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 23)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 26)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 25)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.Pack.spot (Nat.pow 23 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25)))))
       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25)))) 2))) (Tropic.Pack.spot (Nat.pow 23 23)))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 26)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q201 _ q199) 1
       (@Tropic.checked q7 q37 _ 23 rfl rfl) q204 :) :); have q207 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q190) (Tropic.Step.cmp_z q7 q9 q2 q10 q1) :); have q208 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q7 q37 8 q25 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 4 q21 23 rfl rfl) (Classical.byContradiction q206) q207 (Tropic.Mag.twoMark q7 q40) :); have q209 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q74 _ q191) _ (Tropic.Mag.plus _ _ _ _ q192 _ q208) :); have q211 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q37 0 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q37 1 q2 23 rfl rfl) q1 q12 _
       (Tropic.Mag.plus _ _ _ _ q73 _ q209) q210 :); have q212 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q211 q172) q174 :); have q213 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q212 q176) q178 :);
       have q214 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q213 q181) q182 :); (Tropic.Mag.finish _ _ q214 :)
     exact Classical.byContradiction q215)
  ey_surj := by
    intro s p x h1 h2 h3 h4
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @HotPage.ey_surj _ _ (@Pages.toHotPage _ _ qi1) _ _ _ h1 h2 h3 h4
     exact Sends.atHigh _ q1 (@Rules.epi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@ey z ρ o F s p x)))
  ey_vy := by
    intro s p x y A h1 h2 h3
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @HotPage.ey_vy _ _ (@Pages.toHotPage _ _ qi1) _ _ _ _ _ h1 h2 (pass F h3)
     have q2 := Portal.Maps.comp (@ey z ρ o F s p y) (@vy z ρ o F p x y A)
     have q3 := @fly z ρ o F s p Mode.canon Mode.canon (Params.vertical z.toParams p A)
     have q4 := @Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Plates.verY (KitParts.out o) s p Mode.canon Mode.canon A) q3 (@ey z ρ o F s p x)
     exact Sends.atHigh _ q1 (Rules.map_eq q2 q4))
  fly_one := by
    intro s p m h1 h2 h3
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @HotPage.fly_one _ _ (@Pages.toHotPage _ _ qi1) _ _ _ h1 h2 h3
     exact Sends.atHigh _ q1 (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@fly z ρ o F s p m m _) (@Portal.id _ _ _ _ _ _ _ _ _ _)))
  fly_add := by
    intro s p m n A B h1 h2 h3 h4 h5 h6
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @HotPage.fly_add _ _ (@Pages.toHotPage _ _ qi1) _ _ _ _ _ _ h1 h2 h3 h4 (Iff.mpr (@flies z ρ o F s p m n A) h5) (Iff.mpr (@flies z ρ o F s p m n B) h6)
     exact Sends.atHigh _ q1 (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@fly z ρ o F s p m n _) (@Portal.Maps.add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@fly z ρ o F s p m n A) (@fly z ρ o F s p m n B))))
  fly_mul := by
    intro s p m n o A B h1 h2 h3 h4 h5 h6 h7
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     have q1 := @HotPage.fly_mul _ _ (@Pages.toHotPage _ _ qi2) _ _ _ _ _ _ _ h1 h2 h3 h4 h5 (Iff.mpr (@flies z ρ qi1 F s p n o A) h6) (Iff.mpr (@flies z ρ qi1 F s p m n B) h7)
     exact Sends.atHigh _ q1 (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@fly z ρ qi1 F s p m o _) (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@fly z ρ qi1 F s p n o A) (@fly z ρ qi1 F s p m n B))))
  resY_fly := by
    intro s t p m n A h1 h2 h3 h4 h5 h6
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @HotPage.resY_fly _ _ (@Pages.toHotPage _ _ qi1) _ _ _ _ _ _ h1 h2 h3 h4 h5 (Iff.mpr (@flies z ρ o F s p m n A) h6)
     exact Sends.atHigh _ q1 (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@resY z ρ o F s t p n) (@fly z ρ o F s p m n A))
       (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@fly z ρ o F t p m n A) (@resY z ρ o F s t p m))))
  radY_fly := by
    intro s p m n A h1 h2 h3 h4 h5 a
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @HotPage.radY_fly _ _ (@Pages.toHotPage _ _ qi1) _ _ _ _ _ h1 h2 h3 h4 (Iff.mpr (@flies z ρ o F s p m n A) h5) a
     exact Sends.atHigh _ q1 (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@radY z ρ o F s p n a) (@fly z ρ o F s p m n A))
       (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@fly z ρ o F s p m n A) (@radY z ρ o F s p m a))))
  fly_mask_le := crew.fly_mask_le
  Y_off := crew.Y_off
  powY_range_le := by
    intro s p m e h h1 h2 h3 h4 h5
    (suffices q0 : Scale.Mod ρ.L h from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @HotPage.powY_range_le _ _ (@Pages.toHotPage _ _ qi1) _ _ _ _ _ h1 h2 h3 (mod F h4) h5
        have q2 := Chassis.C._proof_2 z.toChassis
        have q3 := Chassis.C._proof_2 ((KitParts.out o).toChassis)
        have q4 := @fly z ρ o F s p m m (Params.vertical z.toParams p (Params.powMat z.toParams p (hnatCast e)))
        have q5 := @Portal.Maps.range _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Plates.powY (KitParts.out o) s p m e) q4
        have q6 := Portal.Gentle.roll (@gentle_Y z ρ o F s p m) (@Portal.top _ _ _ _ _ _ _ _ _ _) (@Tune.fix_res _ _ _ h q0)
        have q7 := @Rules.sub_le _ _ _ _ _ _ _ _ _ _ _ (Obj.rollIm (Plates.Y z s p m) (Scale.res z.G h)) _ (Obj.rollIm (Plates.Y (KitParts.out o) s p m) (Scale.res (KitParts.out o).G h)) q5 q6
        exact Sends.atHigh _ q1 q7))
    all_goals assumption
  le_powY_range := by
    intro s p m e h h1 h2 h3 h4 h5
    (suffices q0 : Scale.Mod ρ.L h from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @HotPage.le_powY_range _ _ (@Pages.toHotPage _ _ qi1) _ _ _ _ _ h1 h2 h3 (mod F h4) h5
        have q2 := Chassis.C._proof_2 z.toChassis
        have q3 := Chassis.C._proof_2 ((KitParts.out o).toChassis)
        have q4 := Portal.Gentle.roll (@gentle_Y z ρ o F s p m) (@Portal.top _ _ _ _ _ _ _ _ _ _) (@Tune.fix_res _ _ _ h q0)
        have q5 := @fly z ρ o F s p m m (Params.vertical z.toParams p (Params.powMat z.toParams p (hnatCast e)))
        have q6 := @Portal.Maps.range _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Plates.powY (KitParts.out o) s p m e) q5
        have q7 := @Rules.sub_le _ _ _ _ _ _ _ _ _ _ (Obj.rollIm (Plates.Y z s p m) (Scale.res z.G h)) _ (Obj.rollIm (Plates.Y (KitParts.out o) s p m) (Scale.res (KitParts.out o).G h)) _ q4 q6
        exact Sends.atHigh _ q1 q7))
    all_goals assumption
  cost_canon := by
    intro s p h1 h2
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @HotPage.cost_canon _ _ (@Pages.toHotPage _ _ qi1) _ _ h1 h2
     exact Sends.atHigh _ q1 (@Rules.span_eq _ _ _ _ _ _ _ (@cost z ρ o F s p _) (@Tune.zero _ _ _)))
  cost_twist_mass := by
    intro s p m e h1 h2 h3 h4
    (suffices q0 : Scale.Mod ρ.L (Params.fare z.toParams p e * Slot.nu s) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @HotPage.cost_twist_mass _ _ (@Pages.toHotPage _ _ qi1) _ _ _ _ h1 h2 h3 h4
        have q2 := @unit_mul z ρ o F (Scale.res z.G (Params.fare z.toParams p e * Slot.nu s)) (Scale.res (KitParts.out o).G (Params.fare (KitParts.out o).toParams p e * Slot.nu s)) (@Tune.fix_res z.G _ F.tune _ q0)
        have q3 := Rules.span_eq (@cost z ρ o F s p (Mode.twist m e)) (Tune.Span.sub (@cost z ρ o F s p m) q2)
        exact Sends.atHigh _ q1 q3))
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Params.fare z.toParams p e * Slot.nu s
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 := (KitParts.out o).toParams
     let q5 := q4.toSettings
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Tropic.Step.two q7
     let q9 := Scale.v ρ.L
     let q10 := Tropic.Step.one q7
     have q11 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q10) (Iff.refl (¬Grow 2 (Scale.v q5.G) 1)) (And.left (Settings.on_G q5))
     let q12 := z.toSettings
     let q13 := Scale.v q12.sharp
     have q14 := Tropic.Step.cmp_link q7 q13 q9 q10 (And.right (@And.right _ _ (Settings.on_G q5))) (Tropic.Step.cmp_z _ _ _ _ q11)
     let q15 := hintCast e * HPrime.log p
     let q16 : (Hy ℝ) := hnatCast q12.n
     let q17 := Tropic.Op.inv q7 q16
     let q18 := HB.ell (Slot.I s)
     let q19 := Slot.t s * Slot.ell s
     let q20 := (Slot.a s)⁻¹
     let q21 := Slot.mu s / Slot.a s
     let q22 := Params.slotCap q4
     let q23 := Tropic.Op.sub q7 (Slot.nu s) q21
     let q24 := Scale.v q12.h
     let q25 := Params.floorWide q4
     let q26 := Scale.v (Params.d q4)
     let q27 := Tropic.Op.sub q7 q20 q22
     let q28 := Tropic.Op.sub q7 (Slot.t s) q22
     let q29 := Slot.mu s / Slot.b s
     let q30 := Tropic.Op.sub q7 q29 (Slot.nu s)
     let q31 := HB.b (Slot.I s)
     let q32 := HB.a (Slot.I s)
     let q33 : (Tropic.Basis q7) := { base := 43, env := Tropic.fork q7 16 (Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q2) (Tropic.fork q7 2 (fun h => hintCast e) fun h => HPrime.log p))
                                        (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q15) fun h => q17) (Tropic.fork q7 6 (fun h => q15 / q16) fun h => Slot.nu s))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h =>
                                        hintCast e / hnatCast q5.n) fun h => Slot.t s) (Tropic.fork q7 10 (fun h => q18) fun h => q19)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q20) fun h => q21) (Tropic.fork q7 14 (fun h =>
                                        Tropic.Step.cost q7 q22) (Tropic.fork q7 15 (fun h => q22) fun h => q23))))) (Tropic.fork q7 24 (Tropic.fork q7 20 (Tropic.fork q7 18 (Tropic.fork q7 17 (fun h => q5.bar) fun h => q24)
       (Tropic.fork q7 19 (fun h => Tropic.Step.cost q7 q24) fun h => q9)) (Tropic.fork q7 22 (Tropic.fork q7 21 (fun h => Tropic.Step.cost q7 q9) fun h => q25) (Tropic.fork q7 23 (fun h => Tropic.Step.cost q7 q25) fun h => q26)))
       (Tropic.fork q7 28 (Tropic.fork q7 26 (Tropic.fork q7 25 (fun h => Tropic.Step.cost q7 q26) fun h => q27) (Tropic.fork q7 27 (fun h => q28) fun h => Tropic.Op.sub q7 q10 q18)) (Tropic.fork q7 30 (Tropic.fork q7 29 (fun h => q30)
       fun h => q29) (Tropic.fork q7 31 (fun h => Tropic.Op.sub q7 q31 q32) (Tropic.fork q7 32 (fun h => q32) fun h => q31))))) }
     have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q33 0 q10 43 rfl rfl)
     let q35 := Scale.v q12.r
     let q36 := Scale.v q5.u
     let q37 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q9 q26) q35) q24) q22) q25) q36
     have q38 := Tropic.Mag.ofUnit _ _ q37 _ (Tropic.Mag.negUnit _ _ _ q34)
     have q39 := Tropic.spot_intro q7 q33 2 (hintCast e) 43 rfl rfl
     have q40 := Tropic.spot_intro q7 q33 3 (HPrime.log p) 43 rfl rfl
     have q55 := @Iff.mp _ (¬Tropic.Cmp q7 q13 q16 (hnatCast q12.T ^ 4)) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q5))
     have q57 := fun (q54 : Tropic.Good q7 false false q17) => have q56 := (Iff.mp (Tropic.Step.inv_good q7 q16 q17 rfl false false) q54 :); (Tropic.Step.cmp_z _ _ _ _ q55 q56 :)
     have q61 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q37 _ q25 (@Tropic.Mag.leftMark q7 q37 _ q36 (@Tropic.Mag.rootMark q7 q37)))
     have q62 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q61)
     let q65 := Tropic.Step.zero q7
     have q67 := fun (q64 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q65 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q7 (Slot.t s) true q64)
     have q70 := fun (q68 : Tropic.Good q7 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 q65 q18) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q7 q18 true q68)
     have q71 := Tropic.Step.prod_nz q7 (Slot.t s) q18 q19 rfl q67 q70
     have q72 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q33 9 (Slot.t s) 43 rfl rfl) _ _ (Tropic.spot_intro q7 q33 10 q18 43 rfl rfl) _ _ (Tropic.spot_intro q7 q33 11 q19 43 rfl rfl) rfl q71
     have q75 := fun (q73 : Tropic.Good q7 false false q20) => @Iff.mp (0 < q32) (¬Tropic.Good q7 true true q32) (Tropic.Op.ltNot q7 q65 q32) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q32 q20 rfl _ _)
       (@Tropic.Step.of_zero q7 q20 _ q73))
     have q76 := Tropic.Step.prod_nz q7 q19 q20 q21 (Tropic.Op.divRow q7 q19 q32) q71 q75
     have q77 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q33 11 q19 43 rfl rfl) _ _ (Tropic.spot_intro q7 q33 12 q20 43 rfl rfl) _ _ (Tropic.spot_intro q7 q33 13 q21 43 rfl rfl) (Tropic.Op.divRow q7 q19 q32) q76
     have q78 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q37 _ q72) _ (Tropic.Mag.ofUnit _ _ q37 _ q77)
     have q81 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q37 _ q25 (@Tropic.Mag.leftMark q7 q37 _ q36 (@Tropic.Mag.rootMark q7 q37)))
     have q82 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q33 14 _ 43 rfl rfl) q81
     have q83 := @Iff.mp _ (¬Tropic.Cmp q7 q36 q22 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q4)))
     have q84 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q33 15 q22 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q33 14 _ 43 rfl rfl) (Tropic.Step.cost_lb q7 q22) (Tropic.Step.cmp_z _ _ _ _ q83) (Tropic.Mag.twoMark q7 q37)
     have q85 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q82 2) _ (Tropic.Mag.times _ _ _ _ q84 2)
     have q90 := Tropic.spot_intro q7 q33 7 (Slot.nu s) 43 rfl rfl
     have q92 := Tropic.Lin.ofZero _ _ false (Slot.nu s) _ (@Tropic.Lin.rzNeg q7 q33 _ (@Tropic.Lin.radd q7 q33 q23 _ (Tropic.spot_intro q7 q33 16 q23 43 rfl rfl) q21 _ (Tropic.spot_intro q7 q33 13 q21 43 rfl rfl) _ _ q90
       (@Tropic.Op.subRow q7 _ q21)))
     have q103 := @Iff.mp _ (Tropic.Good q7 true true q27) (Tropic.Op.leSub q7 q20 q22) (@And.left _ _ (@And.right _ _ h1))
     have q104 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q7 q33 26 q27 43 rfl rfl) q103
     have q109 := fun (q107 : Tropic.Good q7 true true q20) => @Iff.mp (0 < q32) (¬Tropic.Good q7 true true q32) (Tropic.Op.ltNot q7 q65 q32) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q32 q20 rfl _ _) q107)
     have q111 := fun (q101 : ¬Tropic.Promo q7 true q20 q22) => have q102 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q33 15 q22 43 rfl rfl) q101 :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 15))) q102 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26))) q104 :); have q106 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q33 _ q20 _ (@Tropic.Lin.radd q7 q33 q27 _
       (@Tropic.spot_intro q7 q33 26 q27 43 rfl rfl) q22 _ (Tropic.spot_intro q7 q33 15 q22 43 rfl rfl) q20 _ (Tropic.spot_intro q7 q33 12 q20 43 rfl rfl) (@Tropic.Op.subRow q7 q20 q22))) _ q105 :);
       (Tropic.Lin.finish q7 q33 true q20 true (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.spot_intro q7 q33 12 q20 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 26)) (Tropic.Pack.spot
          (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26))))) q106 0
          (@Tropic.checked q7 q33 _ 43 rfl rfl) q109 :)
     have q112 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q111)
     have q113 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q33 12 q20 43 rfl rfl) _ _ (Tropic.spot_intro q7 q33 15 q22 43 rfl rfl) q112 q75 (Tropic.Mag.twoMark q7 q37)
     have q116 := @Iff.mp _ (Tropic.Good q7 true true q28) (Tropic.Op.leSub q7 (Slot.t s) q22) (@And.right _ _ (@And.right _ _ h1))
     have q117 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q7 q33 27 q28 43 rfl rfl) q116
     have q121 := fun (q114 : ¬Tropic.Cmp q7 q8 (Slot.t s) q22) => have q115 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q33 15 q22 43 rfl rfl) q114 :); have q118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 43 15))) q115 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27))) q117 :); have q119 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q33 _ _ _ (@Tropic.Lin.radd q7 q33 q28 _
       (@Tropic.spot_intro q7 q33 27 q28 43 rfl rfl) q22 _ (Tropic.spot_intro q7 q33 15 q22 43 rfl rfl) _ _ (Tropic.spot_intro q7 q33 9 (Slot.t s) 43 rfl rfl) (@Tropic.Op.subRow q7 _ q22))) _ q118 :);
       (Tropic.Lin.finish q7 q33 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.spot_intro q7 q33 9 (Slot.t s) 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 27))
          (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27))))) q119 0
          (@Tropic.checked q7 q33 _ 43 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q65 (Slot.t s)) (Slot.t_pos s)) :)
     have q122 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q33 9 (Slot.t s) 43 rfl rfl) _ _ (Tropic.spot_intro q7 q33 15 q22 43 rfl rfl) (Classical.byContradiction q121) q67 (Tropic.Mag.twoMark q7 q37)
     have q124 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q7 q33 _ (@Tropic.Lin.radd q7 q33 _ _ (@Tropic.spot_intro q7 q33 28 _ 43 rfl rfl) q18 _ (Tropic.spot_intro q7 q33 10 q18 43 rfl rfl) q10 _
       (Tropic.spot_intro q7 q33 0 q10 43 rfl rfl) (@Tropic.Op.subRow q7 q10 q18)))
     have q128 := fun (q126 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q10 q18)) => @Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q7 q18 q10) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q10 q18) (@Tropic.Step.sign_cover q7 _ q126))
     have q129 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q7 q33 28 _ 43 rfl rfl) (Classical.byContradiction q128)
     have q132 := fun (q123 : ¬Tropic.Cmp q7 q8 q18 q10) => have q125 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q33 0 q10 43 rfl rfl) q123 :); have q130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 0))) q125 (Tropic.Pack.spot (Nat.pow 43 28)) q129 :); (Tropic.Lin.finish q7 q33 true q18 true (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.spot_intro q7 q33 10 q18 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 28)) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.spot (Nat.pow 43 28)))) (Tropic.Lin.plus _ _ _ _ _ q124 _ q130) 0
                                                                            (@Tropic.checked q7 q33 _ 43 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q65 q18) (HB.ell_pos (Slot.I s))) :)
     have q133 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q33 10 q18 43 rfl rfl) _ _ (Tropic.spot_intro q7 q33 0 q10 43 rfl rfl) (Classical.byContradiction q132) q70 (Tropic.Mag.twoMark q7 q37)
     have q137 := @Iff.mp _ (¬Tropic.Cmp q7 q36 q5.bar q10) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q12))
     have q138 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 q33 17 _ 43 rfl rfl) _ _ (Tropic.spot_intro q7 q33 0 q10 43 rfl rfl) (@And.right _ _ (@Settings.on_r q5)) (Tropic.Step.cmp_z _ _ _ _ q137)
       (@Tropic.Mag.rightMark q7 q37 _ q35 (Tropic.Mag.leftMark _ _ _ _ q61))
     have q139 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q33 0 q10 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q33 17 _ 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q4))) q14 _ q138
       (@Tropic.checked q7 q33 _ 43 rfl rfl)
     have q140 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q33 19 _ 43 rfl rfl) (@Tropic.Mag.rightMark q7 q37 _ q24 q61)
     have q141 := @Iff.mp _ (¬Tropic.Cmp q7 q35 q24 q10) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q5))
     have q142 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q33 18 q24 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q33 19 _ 43 rfl rfl) (Tropic.Step.cost_lb q7 q24) (Tropic.Step.cmp_z _ _ _ _ q141) (Tropic.Mag.twoMark q7 q37)
     have q143 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q37 _ q34) _ (Tropic.Mag.plus _ _ _ _ q140 _ q142)
     have q144 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q33 0 q10 43 rfl rfl) _ _ (Tropic.spot_intro q7 q33 18 q24 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q5))) q14 _ q143
       (@Tropic.checked q7 q33 _ 43 rfl rfl)
     have q146 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q37 _ q34) _ (@Tropic.Mag.plus q7 q33 q37 _ (@Tropic.Mag.marked q7 q33 q37 q9 _ (@Tropic.spot_intro q7 q33 21 _ 43 rfl rfl) (@Tropic.Mag.leftMark q7 q37 q9 q26 q62)) _
       (@Tropic.Mag.weak q7 q33 q37 q8 q9 _ (Tropic.spot_intro q7 q33 20 q9 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q33 21 _ 43 rfl rfl) (@Tropic.Step.cost_lb q7 q9) (Tropic.Step.cmp_z _ _ _ _ q11) (Tropic.Mag.twoMark q7 q37)))
     have q147 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q33 0 q10 43 rfl rfl) _ _ (Tropic.spot_intro q7 q33 20 q9 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ (Settings.on_G q5)))) q14 _ q146
       (@Tropic.checked q7 q33 _ 43 rfl rfl)
     have q148 := @Iff.mp _ (¬Tropic.Cmp q7 q22 q25 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q4)))
     have q149 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q33 23 _ 43 rfl rfl) (@Tropic.Mag.rightMark q7 q37 _ q25 (@Tropic.Mag.leftMark q7 q37 _ q36 (@Tropic.Mag.rootMark q7 q37)))
     have q150 := @Iff.mp _ (¬Tropic.Cmp q7 q36 q25 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q4)))
     have q151 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q33 22 q25 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q33 23 _ 43 rfl rfl) (Tropic.Step.cost_lb q7 q25) (Tropic.Step.cmp_z _ _ _ _ q150) (Tropic.Mag.twoMark q7 q37)
     have q152 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q37 _ q34) _ (Tropic.Mag.plus _ _ _ _ q149 _ q151)
     have q153 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q33 0 q10 43 rfl rfl) _ _ (Tropic.spot_intro q7 q33 22 q25 43 rfl rfl) q148 q14 _ q152 (@Tropic.checked q7 q33 _ 43 rfl rfl)
     have q155 := @Iff.mp _ (¬Tropic.Cmp q7 q25 q26 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q4)))
     have q156 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q37 _ q34) _ (@Tropic.Mag.plus q7 q33 q37 _ (@Tropic.Mag.marked q7 q33 q37 q26 _ (@Tropic.spot_intro q7 q33 25 _ 43 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q62)) _
       (@Tropic.Mag.weak q7 q33 q37 q8 q26 _ (Tropic.spot_intro q7 q33 24 q26 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q33 25 _ 43 rfl rfl) (@Tropic.Step.cost_lb q7 q26) (@Tropic.Step.cmp_z q7 q25 q26 q10 q155) (Tropic.Mag.twoMark q7 q37)))
     have q157 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q33 0 q10 43 rfl rfl) _ _ (Tropic.spot_intro q7 q33 24 q26 43 rfl rfl) q155 q14 _ q156 (@Tropic.checked q7 q33 _ 43 rfl rfl)
     have q158 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q33 0 q10 43 rfl rfl) _ _ (Tropic.spot_intro q7 q33 24 q26 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q4))) q14 _ q156
       (@Tropic.checked q7 q33 _ 43 rfl rfl)
     have q169 := Tropic.Lin.ofZero _ _ true q23 _ (@Tropic.Lin.rzPlus q7 q33 _ (@Tropic.Lin.radd q7 q33 q30 _ (@Tropic.spot_intro q7 q33 29 q30 43 rfl rfl) _ _ q90 q29 _ (@Tropic.spot_intro q7 q33 30 q29 43 rfl rfl)
       (@Tropic.Op.subRow q7 q29 _)) _ (@Tropic.Lin.radd q7 q33 q23 _ (Tropic.spot_intro q7 q33 16 q23 43 rfl rfl) q21 _ (Tropic.spot_intro q7 q33 13 q21 43 rfl rfl) _ _ q90 (@Tropic.Op.subRow q7 _ q21)))
     have q173 := fun (q171 : ¬Tropic.Good q7 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q65 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q171)
     have q176 := fun (q174 : ¬Tropic.Good q7 true false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 q65 q18) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q174)
     have q177 := Tropic.Step.prod_sign q7 (Slot.t s) q18 q19 rfl false false (Classical.byContradiction q173) (Classical.byContradiction q176)
     let q178 := Tropic.Op.inv q7 q31
     have q180 := Tropic.Lin.ofZero _ _ true q31 _ (@Tropic.Lin.rzNeg q7 q33 _ (@Tropic.Lin.radd q7 q33 _ _ (@Tropic.spot_intro q7 q33 31 _ 43 rfl rfl) q32 _ (@Tropic.spot_intro q7 q33 32 q32 43 rfl rfl) q31 _
       (Tropic.spot_intro q7 q33 33 q31 43 rfl rfl) (@Tropic.Op.subRow q7 q31 q32)))
     have q183 := fun (q181 : ¬Tropic.Good q7 true false q20) => @Iff.mp (0 < q32) (¬Tropic.Good q7 true true q32) (Tropic.Op.ltNot q7 q65 q32) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q32 q20 rfl _ _)
       (@Tropic.Step.sign_cover q7 q20 q181))
     have q184 := Iff.mp (Tropic.Step.inv_good q7 q32 q20 rfl true false) (Classical.byContradiction q183)
     have q185 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (Tropic.spot_intro q7 q33 32 q32 43 rfl rfl) q184
     have q188 := fun (q186 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q31 q32)) => Iff.mp (Tropic.Op.ltNot q7 q32 q31) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q31 q32) (@Tropic.Step.sign_cover q7 _ q186))
     have q189 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (@Tropic.spot_intro q7 q33 31 _ 43 rfl rfl) (Classical.byContradiction q188)
     have q190 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 32)) q185 (Tropic.Pack.spot (Nat.pow 43 31)) q189
     have q192 := fun (q179 : ¬Tropic.Good q7 true false q31) => Tropic.Lin.finish q7 q33 true q31 false (Tropic.Pack.spot (Nat.pow 43 33)) (Tropic.spot_intro q7 q33 33 q31 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 31)) (Tropic.Pack.spot (Nat.pow 43 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 33))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 32)) (Tropic.Pack.spot
       (Nat.pow 43 31)))) (Tropic.Lin.plus _ _ _ _ _ q180 _ q190) 0 (@Tropic.checked q7 q33 _ 43 rfl rfl) q179
     have q193 := Iff.mpr (Tropic.Step.inv_good q7 q31 q178 rfl true false) (Classical.byContradiction q192)
     have q194 := Tropic.Step.prod_sign q7 q19 q178 q29 (Tropic.Op.divRow q7 q19 q31) false false q177 q193
     have q195 := fun (q170 : Tropic.Promo q7 false q23 q29) => Tropic.Step.promo_sign _ _ _ _ q170 q194
     have q196 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q33 30 q29 43 rfl rfl) q195
     have q197 := Tropic.Lin.plus _ _ _ _ _ q169 (Tropic.Pack.spot (Nat.pow 43 30)) q196
     have q198 := @Iff.mp _ (Tropic.Good q7 true true q30) (Tropic.Op.leSub q7 q29 (Slot.nu s)) (And.left (Slot.nu_bounds s))
     have q199 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q7 q33 29 q30 43 rfl rfl) q198
     have q212 := Tropic.checked q7 q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.Pack.spot (Nat.pow 43 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 43 2)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11))
       (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14))) 2)
       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 43 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 15))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16))))))))) 43 rfl rfl
     have q217 := fun (q1 : ¬Scale.Mod ρ.L q2) => have q43 := (fun (q41 : Tropic.Good q7 false false q15) => Tropic.Step.cmp_z q7 q9 q2 q10 q1 (@Tropic.Step.prod_left q7 _ _ q2 rfl (@Tropic.Step.prod_left q7 q15 q17 _
       (@Tropic.Op.divRow q7 q15 q16) q41)) :); have q44 := (Tropic.Mag.ofMul _ _ _ _ q39 _ _ q40 _ _ (Tropic.spot_intro q7 q33 4 q15 43 rfl rfl) rfl q43 :); have q45 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q38 2) _
       (Tropic.Mag.ofUnit _ _ q37 _ q44) :); have q48 := (fun (q46 : Tropic.Good q7 false false (q15 / q16)) => Tropic.Step.cmp_z q7 q9 q2 q10 q1 (@Tropic.Step.prod_left q7 _ _ q2 rfl q46) :); have q49 := (Tropic.Mag.ofMul _ _ _ _
       (Tropic.spot_intro q7 q33 4 q15 43 rfl rfl) _ _ (Tropic.spot_intro q7 q33 5 q17 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q33 6 _ 43 rfl rfl) (Tropic.Op.divRow q7 q15 q16) q48 :); have q50 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.ofUnit _ _ q37 _ q49) _ (@Tropic.Mag.ofUnit q7 q33 q37 _ (@Tropic.Mag.ofMul q7 q33 _ _ (@Tropic.spot_intro q7 q33 6 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q33 7 _ 43 rfl rfl) q2 _
       (@Tropic.spot_intro q7 q33 1 q2 43 rfl rfl) rfl (@Tropic.Step.cmp_z q7 q9 q2 q10 q1))) :); have q53 := (fun (q51 : Tropic.Good q7 false false (hintCast e)) => Tropic.Step.cmp_z q7 q9 q2 q10 q1 (@Tropic.Step.prod_left q7 _ _ q2 rfl
       (@Tropic.Step.prod_left q7 q15 q17 _ (Tropic.Op.divRow q7 q15 q16) (@Tropic.Step.prod_left q7 _ _ q15 rfl q51))) :); have q58 := (Tropic.Step.prod_nz q7 (hintCast e) q17 (hintCast e / hnatCast q5.n) (Tropic.Op.divRow q7
       (hintCast e) q16) q53 q57 :); have q59 := (Tropic.Mag.ofMul _ _ _ _ q39 _ _ (Tropic.spot_intro q7 q33 5 q17 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q33 8 _ 43 rfl rfl) (Tropic.Op.divRow q7 (hintCast e) q16) q58 :);
       have q60 := (Tropic.Mag.ofUnit _ _ q37 _ (Tropic.Mag.negUnit _ _ _ q59) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 q33 8 _ 43 rfl rfl) _ _ (Tropic.spot_intro q7 q33 0 q10 43 rfl rfl) h4 q58
       (Tropic.Mag.rightMark _ _ _ _ q62) :); have q79 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q60 _ q63) _ q78 :); have q80 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q45 _ q50) _ q79 :); have q88 := (fun
       (q86 : Tropic.Good q7 false false (HPrime.log p)) => Tropic.Step.cmp_z q7 q9 q2 q10 q1 (@Tropic.Step.prod_left q7 _ _ q2 rfl (@Tropic.Step.prod_left q7 q15 q17 _ (Tropic.Op.divRow q7 q15 q16)
       (@Tropic.Step.prod_right q7 _ _ q15 rfl q86))) :); have q89 := (Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ (Tropic.spot_intro q7 q33 0 q10 43 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q5 p) h2) q88 (@Tropic.Mag.rightMark q7 q37 _ q36
       (@Tropic.Mag.rootMark q7 q37)) :); have q94 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q33 q37 _ (@Tropic.Mag.ofMul q7 q33 _ _ (@Tropic.spot_intro q7 q33 6 _ 43 rfl rfl) _ _ q90 q2 _
       (Tropic.spot_intro q7 q33 1 q2 43 rfl rfl) rfl (@Tropic.Step.cmp_z q7 q9 q2 q10 q1))) _ q60 :); have q95 := (Tropic.Mag.plus _ _ _ _ q94 _ (@Tropic.Mag.plus q7 q33 q37 _ q63 _ (Tropic.Mag.ofUnit _ _ q37 _ q72)) :);
       have q96 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q33 q37 _ (Tropic.Mag.times _ _ _ _ q38 2) _ (@Tropic.Mag.plus q7 q33 q37 _ (Tropic.Mag.ofUnit _ _ q37 _ q44) _ (Tropic.Mag.ofUnit _ _ q37 _ q49))) _ q95 :); have q99 := (fun
       (q97 : Tropic.Good q7 false false (Slot.nu s)) => Tropic.Step.cmp_z q7 q9 q2 q10 q1 (@Tropic.Step.prod_right q7 _ _ q2 rfl q97) :); have q160 := (fun (q93 : Tropic.Cmp q7 q8 (Slot.nu s) q21) =>
       have q100 := (Tropic.Mag.weak _ _ _ _ _ _ q90 _ _ (Tropic.spot_intro q7 q33 13 q21 43 rfl rfl) q93 q99 (Tropic.Mag.twoMark q7 q37) :); have q134 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q100 _ q113) _
       (Tropic.Mag.plus _ _ _ _ q122 _ q133) :); have q135 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q33 q37 _ (@Tropic.Mag.plus q7 q33 q37 _ (Tropic.Mag.ofUnit _ _ q37 _ q77) _ (Tropic.Mag.times _ _ _ _ q82 2)) _
       (@Tropic.Mag.plus q7 q33 q37 _ (Tropic.Mag.times _ _ _ _ q84 2) _ q89)) _ q134 :); have q136 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q33 0 q10 43 rfl rfl) _ _ (Tropic.spot_intro q7 q33 1 q2 43 rfl rfl) q1 q14 _
       (Tropic.Mag.plus _ _ _ _ q96 _ q135) (@Tropic.checked q7 q33 _ 43 rfl rfl) :); have q145 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q136 q139) q144 :); have q154 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q145 q147) q153 :); have q159 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q154 q157) q158 :); (Tropic.Mag.finish _ _ q159 :) :); have q161 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q7 q33 13 q21 43 rfl rfl) q160 :); have q165 := (fun (q91 : ¬Tropic.Cmp q7 q8 (Slot.nu s) q23) => have q162 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q33 16 q23 43 rfl rfl) q91 :);
       have q163 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 13)) q161 (Tropic.Pack.spot (Nat.pow 43 16)) q162 :); (Tropic.Lin.finish q7 q33 false (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 43 7)) q90 (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13))
       (Tropic.Pack.spot (Nat.pow 43 16)))) (Tropic.Lin.plus _ _ _ _ _ q92 _ q163) 0 (@Tropic.checked q7 q33 _ 43 rfl rfl) q99 :) :); have q166 := (Tropic.Mag.weak _ _ _ _ _ _ q90 _ _ (Tropic.spot_intro q7 q33 16 q23 43 rfl rfl)
       (Classical.byContradiction q165) q99 (Tropic.Mag.twoMark q7 q37) :); have q167 := (Tropic.Mag.plus _ _ _ _ q85 _ (Tropic.Mag.plus _ _ _ _ q89 _ q166) :); have q205 := (fun (q202 : Tropic.Good q7 true false q23) =>
       have q203 := (Tropic.Step.sign_zero _ _ q202 (@Iff.mp _ _ (@Tropic.Op.leSub q7 _ q21) (@And.right _ _ (Slot.nu_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q165) q99 q203 :) :); have q207 := (fun
       (q168 : ¬Tropic.Cmp q7 q8 q23 q21) => have q200 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q33 13 q21 43 rfl rfl) q168 :); have q201 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 29))) q199 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) q200 :); (Tropic.Lin.finish q7 q33 true q23 false (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.spot_intro q7 q33 16 q23 43 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 29)) (Tropic.Pack.spot (Nat.pow 43 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 30)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))))) (Tropic.Pack.spot (Nat.pow 43 30))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 29)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))))) (Tropic.Lin.plus _ _ _ _ _ q197 _ q201) 0 (@Tropic.checked q7 q33 _ 43 rfl rfl) q205 :) :); have q208 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q165) q99 :);
       have q209 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q33 16 q23 43 rfl rfl) _ _ (Tropic.spot_intro q7 q33 13 q21 43 rfl rfl) (Classical.byContradiction q207) q208 (Tropic.Mag.twoMark q7 q37) :);
       have q210 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q33 q37 _ q113 _ q122) _ (Tropic.Mag.plus _ _ _ _ q133 _ q209) :); have q211 := (Tropic.Mag.plus _ _ _ _ q80 _ (Tropic.Mag.plus _ _ _ _ q167 _ q210) :);
       have q213 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q33 0 q10 43 rfl rfl) _ _ (Tropic.spot_intro q7 q33 1 q2 43 rfl rfl) q1 q14 _ q211 q212 :); have q214 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q213 q139) q144 :); have q215 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q214 q147) q153 :); have q216 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q215 q157) q158 :);
       (Tropic.Mag.finish _ _ q216 :)
     exact Classical.byContradiction q217)
  dim_changeY_mass := by
    intro s p m n h1 h2 h3 h4 h5
    (suffices q0 : Scale.Mod ρ.L (Slot.mu s) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @HotPage.dim_changeY_mass _ _ (@Pages.toHotPage _ _ qi1) _ _ _ _ h1 h2 h3 h4 (Iff.mpr (@flies z ρ o F s p m n 1) h5)
        have q2 := Tune.Span.sub (@Tune.Fix.times _ _ _ _ _ _ _ (@fix_B z ρ o F) (@unit_mul z ρ o F _ _ (@Tune.fix_res _ _ _ _ q0))) (@Tune.Span.sub _ _ _ _ _ _ _ (@cost z ρ o F s p n) (@cost z ρ o F s p m))
        have q3 := Portal.Matches.dim (Portal.Maps.range (@fly z ρ o F s p m n 1))
        exact Sends.atHigh _ q1 (Rules.span_eq q3 q2)))
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := (KitParts.out o).toParams
     let q4 := q3.toSettings
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Tropic.Step.two q6
     let q8 := Tropic.Step.one q6
     have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Scale.v ρ.L) q8) (Iff.refl (¬Grow 2 (Scale.v q4.G) 1)) (And.left (Settings.on_G q4))
     have q10 := Tropic.Step.cmp_link q6 (Scale.v q4.sharp) (Scale.v ρ.L) q8 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q9)
     let q12 := Tropic.Step.zero q6
     have q14 := fun (q11 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q12 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q6 (Slot.t s) true q11)
     let q16 := HB.ell (Slot.I s)
     have q18 := fun (q15 : Tropic.Good q6 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16) (Tropic.Op.ltNot q6 q12 q16) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q6 q16 true q15)
     have q19 := Tropic.Step.prod_nz q6 (Slot.t s) q16 (Slot.t s * Slot.ell s) rfl q14 q18
     let q20 := Params.slotCap q3
     let q21 := Params.floorWide q3
     let q22 := Scale.v (Params.d q3)
     let q23 := z.toSettings
     let q24 := Scale.v q23.h
     let q25 := Tropic.Op.sub q6 (Slot.t s) q20
     let q26 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => Slot.t s * Slot.ell s) (Tropic.fork q6 2 (fun h => Slot.t s) fun h => q16))
                                        (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q20) fun h => q20) (Tropic.fork q6 6 (fun h => q21) fun h => Tropic.Step.cost q6 q21))) (Tropic.fork q6 11 (Tropic.fork q6 9
       (Tropic.fork q6 8 (fun h => q22) fun h => Tropic.Step.cost q6 q22) (Tropic.fork q6 10 (fun h => q4.bar) fun h => q24)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 q24) fun h => Scale.v ρ.L) (Tropic.fork q6 14
       (fun h => Tropic.Step.cost q6 (Scale.v ρ.L)) (Tropic.fork q6 15 (fun h => q25) fun h => Tropic.Op.sub q6 q8 q16)))) }
     have q27 := Tropic.spot_intro q6 q26 1 (Slot.t s * Slot.ell s) 13 rfl rfl
     have q28 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Slot.t s * Slot.ell s)
     have q29 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q26 2 (Slot.t s) 13 rfl rfl) _ _ (Tropic.spot_intro q6 q26 3 q16 13 rfl rfl) _ _ q27 q28 q19
     let q30 := Scale.v q23.r
     let q31 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v ρ.L) q20) q21) q22) q30) q24
     have q32 := Tropic.Mag.leftMark q6 q31 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v ρ.L) q20) q21) q22) q30) q24 (Tropic.Mag.rootMark q6 q31)
     have q33 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q32)
     have q34 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q33)
     have q35 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q26 4 _ 13 rfl rfl) q34
     have q36 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q29) _ q35
     let q37 := Scale.v q4.u
     have q38 := @Iff.mp _ (¬Tropic.Cmp q6 q37 q20 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q3)))
     have q39 := Tropic.spot_intro q6 q26 4 (Tropic.Step.cost q6 q20) 13 rfl rfl
     have q40 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q26 5 q20 13 rfl rfl) _ _ q39 (Tropic.Step.cost_lb q6 q20) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.twoMark q6 q31)
     have q43 := @Iff.mp _ (Tropic.Good q6 true true q25) (Tropic.Op.leSub q6 (Slot.t s) q20) (@And.right _ _ (@And.right _ _ h1))
     have q44 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q6 q26 15 q25 13 rfl rfl) q43
     have q48 := fun (q41 : ¬Tropic.Promo q6 true (Slot.t s) q20) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 5 q20 13 rfl rfl) q41 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 5))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q26 _ _ _ (@Tropic.Lin.radd q6 q26 q25 _
       (@Tropic.spot_intro q6 q26 15 q25 13 rfl rfl) q20 _ (Tropic.spot_intro q6 q26 5 q20 13 rfl rfl) _ _ (Tropic.spot_intro q6 q26 2 (Slot.t s) 13 rfl rfl) (@Tropic.Op.subRow q6 _ q20))) _ q45 :);
       (Tropic.Lin.finish q6 q26 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q6 q26 2 (Slot.t s) 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 15))
          (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))))) q46 0
          (@Tropic.checked q6 q26 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q12 (Slot.t s)) (Slot.t_pos s)) :)
     have q49 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48)
     have q50 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q26 2 (Slot.t s) 13 rfl rfl) _ _ (Tropic.spot_intro q6 q26 5 q20 13 rfl rfl) q49 q14 (Tropic.Mag.twoMark q6 q31)
     have q52 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 _ _ (@Tropic.spot_intro q6 q26 16 _ 13 rfl rfl) q16 _ (Tropic.spot_intro q6 q26 3 q16 13 rfl rfl) q8 _
       (Tropic.spot_intro q6 q26 0 q8 13 rfl rfl) (@Tropic.Op.subRow q6 q8 q16)))
     have q56 := fun (q54 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q8 q16)) => @Iff.mp (q16 < 1) _ (Tropic.Op.ltNot q6 q16 q8) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q8 q16) (@Tropic.Step.sign_cover q6 _ q54))
     have q57 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q6 q26 16 _ 13 rfl rfl) (Classical.byContradiction q56)
     have q60 := fun (q51 : ¬Tropic.Cmp q6 q7 q16 q8) => have q53 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q26 0 q8 13 rfl rfl) q51 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 0))) q53 (Tropic.Pack.spot (Nat.pow 13 16)) q57 :); (Tropic.Lin.finish q6 q26 true q16 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q6 q26 3 q16 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 16)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 16)))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q58) 0
                                                                          (@Tropic.checked q6 q26 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q12 q16) (HB.ell_pos (Slot.I s))) :)
     have q61 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 3 q16 13 rfl rfl) _ _ (Tropic.spot_intro q6 q26 0 q8 13 rfl rfl) (Classical.byContradiction q60) q18 (Tropic.Mag.twoMark q6 q31)
     have q62 := Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.plus _ _ _ _ q50 _ q61)
     have q63 := Tropic.checked q6 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
     have q65 := @Iff.mp _ (¬Tropic.Cmp q6 q20 q21 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q3)))
     have q66 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q26 0 q8 13 rfl rfl)
     have q67 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q26 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 q31 _ q21 q33)
     have q68 := @Iff.mp _ (¬Tropic.Cmp q6 q37 q21 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q3)))
     have q69 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q26 6 q21 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 7 _ 13 rfl rfl) (Tropic.Step.cost_lb q6 q21) (Tropic.Step.cmp_z _ _ _ _ q68) (Tropic.Mag.twoMark q6 q31)
     have q70 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q66) _ (Tropic.Mag.plus _ _ _ _ q67 _ q69)
     have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q26 6 q21 13 rfl rfl) q65 q10 _ q70 (@Tropic.checked q6 q26 _ 13 rfl rfl)
     have q72 := @Iff.mp _ (¬Tropic.Cmp q6 q21 q22 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q3)))
     have q73 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q66) _ (@Tropic.Mag.plus q6 q26 q31 _ (@Tropic.Mag.marked q6 q26 q31 q22 _ (@Tropic.spot_intro q6 q26 9 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 q31 _ q22
       (Tropic.Mag.leftMark _ _ _ _ q32))) _ (@Tropic.Mag.weak q6 q26 q31 q7 q22 _ (Tropic.spot_intro q6 q26 8 q22 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 9 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 q22)
       (@Tropic.Step.cmp_z q6 q21 q22 q8 q72) (Tropic.Mag.twoMark q6 q31)))
     have q74 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q26 8 q22 13 rfl rfl) q72 q10 _ q73 (@Tropic.checked q6 q26 _ 13 rfl rfl)
     have q76 := @Iff.mp _ (¬Tropic.Cmp q6 q37 q4.bar q8) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q23))
     have q77 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 q26 10 _ 13 rfl rfl) _ _ (Tropic.spot_intro q6 q26 0 q8 13 rfl rfl) (@And.right _ _ (@Settings.on_r q4)) (Tropic.Step.cmp_z _ _ _ _ q76)
       (@Tropic.Mag.rightMark q6 q31 _ q30 q32)
     have q78 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q8 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 10 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q3))) q10 _ q77
       (@Tropic.checked q6 q26 _ 13 rfl rfl)
     have q79 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q26 12 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 q31 _ q24 (Tropic.Mag.rootMark q6 q31))
     have q80 := @Iff.mp _ (¬Tropic.Cmp q6 q30 q24 q8) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q4))
     have q81 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q26 11 q24 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 12 _ 13 rfl rfl) (Tropic.Step.cost_lb q6 q24) (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.twoMark q6 q31)
     have q82 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q66) _ (Tropic.Mag.plus _ _ _ _ q79 _ q81)
     have q83 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q26 11 q24 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q4))) q10 _ q82
       (@Tropic.checked q6 q26 _ 13 rfl rfl)
     have q85 := Tropic.spot_intro q6 q26 13 (Scale.v ρ.L) 13 rfl rfl
     have q86 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q66) _ (@Tropic.Mag.plus q6 q26 q31 _ (@Tropic.Mag.marked q6 q26 q31 _ _ (@Tropic.spot_intro q6 q26 14 _ 13 rfl rfl) (@Tropic.Mag.leftMark q6 q31 _ q20
       (Tropic.Mag.leftMark _ _ _ _ q33))) _ (@Tropic.Mag.weak q6 q26 q31 q7 _ _ q85 _ _ (@Tropic.spot_intro q6 q26 14 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q6 q31)))
     have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q8 13 rfl rfl) _ _ q85 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ (Settings.on_G q4)))) q10 _ q86 (@Tropic.checked q6 q26 _ 13 rfl rfl)
     have q89 := fun (q1 : ¬Scale.Mod ρ.L (Slot.mu s)) => have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q8 13 rfl rfl) _ _ q27 q1 q10 _ (Tropic.Mag.plus _ _ _ _ q36 _ q62) q63 :);
       have q75 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q64 q71) q74 :); have q84 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q75 q78) q83 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q84 q87) :)
     exact Classical.byContradiction q89)
