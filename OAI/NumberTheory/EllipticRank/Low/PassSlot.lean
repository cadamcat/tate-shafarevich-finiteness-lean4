-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Low.Preflight

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX OAI.NumberTheory.RankCircuits.Square
set_option synthInstance.maxSize 4096

theorem zone_double {plain} (z : Plates plain) {x} (p) (U : (z.V x).Sub) :
    (z.onDouble p U).zone = z.red₂ p U.zone := by
  change _ ⊓ z.red₂ p (z.v x) ⊔ z.den₂ p = _
  rw [inf_eq_left.mpr (z.Q.red_mono p U.hi), ← z.red_den,
    sup_eq_left.mpr (z.Q.red_mono p U.lo)]

namespace Render

variable {z : Plates false} {ρ : Scope z.toParams} {o : KitParts ρ.drop}
variable (F : Render z ρ o)
include F

set_option maxHeartbeats 300000
variable [Pages z]

theorem getTrayPage : TrayPage o.out where
  free_Y₂_mass := by
    intro s p h1 h2
    (suffices q0 : Scale.Mod ρ.L (Slot.mu s) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @TrayPage.free_Y₂_mass _ _ (@Pages.toTrayPage _ _ qi1) _ _ h1 h2
        exact Sends.atHigh _ q1 (@Rules.free _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@gentle_Y₂ z ρ o F s p) (@Portal.top _ _ _ _ _ _ _ _ _ _) _ _ _ _ (@Tune.Fix.mul _ _ _ _ _ _ _ (@Tune.fix2 _ _ _) (@fix_B z ρ o F)) (@unit_mul z ρ o F _ _
          (@Tune.fix_res _ _ _ _ q0)))))
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
     let q4 := Tropic.Step.two q3
     let q5 := Tropic.Step.one q3
     have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q7 := (KitParts.out o).toParams
     have q8 := @Iff.mp _ (¬Tropic.Cmp q3 q4 (Scale.v ρ.L) q5) (Iff.refl (¬Grow 2 (Scale.v q7.G) 1)) (And.left (Settings.on_G q7.toSettings))
     let q9 := z.toSettings
     have q10 := And.right (@And.right _ _ (Settings.on_G q7.toSettings))
     have q11 := Tropic.Step.cmp_link q3 (Scale.v q9.sharp) (Scale.v ρ.L) q5 q10 (Tropic.Step.cmp_z _ _ _ _ q8)
     let q13 := Tropic.Step.zero q3
     have q15 := fun (q12 : Tropic.Good q3 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q3 true true (Slot.t s)) (Tropic.Op.ltNot q3 q13 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q3 (Slot.t s) true q12)
     let q17 := HB.ell (Slot.I s)
     have q19 := fun (q16 : Tropic.Good q3 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q3 true true q17) (Tropic.Op.ltNot q3 q13 q17) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q3 q17 true q16)
     have q20 := Tropic.Step.prod_nz q3 (Slot.t s) q17 (Slot.t s * Slot.ell s) rfl q15 q19
     let q21 := Params.slotCap q7
     let q22 := Params.floorWide q7
     let q23 := Scale.v (Params.d q7)
     let q24 := Scale.v q9.h
     let q25 : (Tropic.Basis q3) := { base := 13, env := Tropic.fork q3 7 (Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => Slot.t s * Slot.ell s) (Tropic.fork q3 2 (fun h => Slot.t s) fun h => q17))
                                        (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => Tropic.Step.cost q3 q21) fun h => q21) (Tropic.fork q3 6 (fun h => q22) fun h => Tropic.Step.cost q3 q22))) (Tropic.fork q3 11 (Tropic.fork q3 9
       (Tropic.fork q3 8 (fun h => q23) fun h => Tropic.Step.cost q3 q23) (Tropic.fork q3 10 (fun h => q9.bar) fun h => q24)) (Tropic.fork q3 13 (Tropic.fork q3 12 (fun h => Tropic.Step.cost q3 q24) fun h => Scale.v ρ.L) (Tropic.fork q3 14
       (fun h => Tropic.Step.cost q3 (Scale.v ρ.L)) (Tropic.fork q3 15 (fun h => Tropic.Op.sub q3 (Slot.t s) q21) fun h => Tropic.Op.sub q3 q5 q17)))) }
     have q26 := Tropic.spot_intro q3 q25 1 (Slot.t s * Slot.ell s) 13 rfl rfl
     have q27 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Slot.t s * Slot.ell s)
     have q28 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q3 q25 2 (Slot.t s) 13 rfl rfl) _ _ (Tropic.spot_intro q3 q25 3 q17 13 rfl rfl) _ _ q26 q27 q20
     have q29 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Scale.v ρ.L) q21) q22) q23) (Scale.v q9.r)) q24) _ q28
     have q30 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Scale.v ρ.L) q21) q22) q23) (Scale.v q9.r)) q24)
     have q31 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q30)
     have q32 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q31)
     have q33 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q3 q25 4 _ 13 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q32)
     let q34 := Scale.v q7.u
     have q35 := @Iff.mp _ (¬Tropic.Cmp q3 q34 q21 q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q7)))
     have q36 := Tropic.spot_intro q3 q25 4 (Tropic.Step.cost q3 q21) 13 rfl rfl
     have q37 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Scale.v ρ.L) q21) q22) q23) (Scale.v q9.r)) q24)
     have q38 := Tropic.Mag.weak _ _ _ q4 _ _ (Tropic.spot_intro q3 q25 5 q21 13 rfl rfl) _ _ q36 (Tropic.Step.cost_lb q3 q21) (Tropic.Step.cmp_z _ _ _ _ q35) q37
     have q41 := Tropic.spot_intro q3 q25 15 (Tropic.Op.sub q3 (Slot.t s) q21) 13 rfl rfl
     have q42 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Slot.t s) q21)) (Tropic.Op.leSub q3 (Slot.t s) q21) (@And.right _ _ (@And.right _ _ h1))
     have q46 := fun (q39 : ¬Tropic.Promo q3 true (Slot.t s) q21) => have q40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q25 5 q21 13 rfl rfl) q39 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 5))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q41 q42) :); have q44 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q25 _ _ _ (@Tropic.Lin.radd q3 q25 _ _
       (@Tropic.spot_intro q3 q25 15 _ 13 rfl rfl) q21 _ (Tropic.spot_intro q3 q25 5 q21 13 rfl rfl) _ _ (Tropic.spot_intro q3 q25 2 (Slot.t s) 13 rfl rfl) (@Tropic.Op.subRow q3 _ q21))) _ q43 :);
       (Tropic.Lin.finish q3 q25 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q3 q25 2 (Slot.t s) 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 15))
          (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))))) q44 0
          (@Tropic.checked q3 q25 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q3 q13 (Slot.t s)) (Slot.t_pos s)) :)
     have q47 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q46)
     have q48 := Tropic.Mag.weak _ _ _ q4 _ _ (Tropic.spot_intro q3 q25 2 (Slot.t s) 13 rfl rfl) _ _ (Tropic.spot_intro q3 q25 5 q21 13 rfl rfl) q47 q15 q37
     have q50 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q3 q25 _ (@Tropic.Lin.radd q3 q25 _ _ (@Tropic.spot_intro q3 q25 16 _ 13 rfl rfl) q17 _ (Tropic.spot_intro q3 q25 3 q17 13 rfl rfl) q5 _
       (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl) (@Tropic.Op.subRow q3 q5 q17)))
     have q54 := fun (q52 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 q5 q17)) => @Iff.mp (q17 < 1) _ (Tropic.Op.ltNot q3 q17 q5) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q3 q5 q17) (@Tropic.Step.sign_cover q3 _ q52))
     have q55 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q3 q25 16 _ 13 rfl rfl) (Classical.byContradiction q54)
     have q58 := fun (q49 : ¬Tropic.Cmp q3 q4 q17 q5) => have q51 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl) q49 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 0))) q51 (Tropic.Pack.spot (Nat.pow 13 16)) q55 :); (Tropic.Lin.finish q3 q25 true q17 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q3 q25 3 q17 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 16)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 16)))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q56) 0
                                                                          (@Tropic.checked q3 q25 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q3 q13 q17) (HB.ell_pos (Slot.I s))) :)
     have q59 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q25 3 q17 13 rfl rfl) _ _ (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl) (Classical.byContradiction q58) q19 q37
     have q60 := Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.plus _ _ _ _ q48 _ q59)
     have q61 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q29 _ q33) _ q60
     have q62 := Tropic.checked q3 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
     have q64 := @Iff.mp _ (¬Tropic.Cmp q3 q21 q22 q5) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q7)))
     have q65 := @Iff.mp _ (¬Tropic.Cmp q3 q34 q22 q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q7)))
     have q66 := Tropic.Mag.weak _ _ _ q4 _ _ (Tropic.spot_intro q3 q25 6 q22 13 rfl rfl) _ _ (@Tropic.spot_intro q3 q25 7 _ 13 rfl rfl) (Tropic.Step.cost_lb q3 q22) (Tropic.Step.cmp_z _ _ _ _ q65) q37
     have q67 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 q25 _ q22 _ (@Tropic.spot_intro q3 q25 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ q22 (Tropic.Mag.leftMark _ _ _ _ q31))) _ q66
     have q68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q25 _ _ (@Tropic.Mag.ofOne q3 q25 _ (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl))) _ q67
     have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl) _ _ (Tropic.spot_intro q3 q25 6 q22 13 rfl rfl) q64 q11 _ q68 (@Tropic.checked q3 q25 _ 13 rfl rfl)
     have q70 := @Iff.mp _ (¬Tropic.Cmp q3 q22 q23 q5) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q7)))
     have q71 := @Iff.mp _ (¬Tropic.Cmp q3 q34 q23 q5) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q7))
     have q72 := Tropic.Mag.weak _ _ _ q4 _ _ (Tropic.spot_intro q3 q25 8 q23 13 rfl rfl) _ _ (@Tropic.spot_intro q3 q25 9 _ 13 rfl rfl) (Tropic.Step.cost_lb q3 q23) (Tropic.Step.cmp_z _ _ _ _ q71) q37
     have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 q25 _ q23 _ (@Tropic.spot_intro q3 q25 9 _ 13 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ q23 q31)) _ q72
     have q74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q25 _ _ (@Tropic.Mag.ofOne q3 q25 _ (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl))) _ q73
     have q75 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl) _ _ (Tropic.spot_intro q3 q25 8 q23 13 rfl rfl) q70 q11 _ q74 (@Tropic.checked q3 q25 _ 13 rfl rfl)
     have q77 := @Iff.mp _ (¬Tropic.Cmp q3 q34 q9.bar q5) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q9))
     have q78 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 q25 10 _ 13 rfl rfl) _ _ (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl) (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ q77) (@Tropic.Mag.rightMark q3 _ _ _
       (Tropic.Mag.leftMark _ _ _ _ q30))
     have q79 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl) _ _ (@Tropic.spot_intro q3 q25 10 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q7))) q11 _ q78
       (@Tropic.checked q3 q25 _ 13 rfl rfl)
     have q80 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v q9.r) q24 q5) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
     have q81 := Tropic.Mag.weak _ _ _ q4 _ _ (Tropic.spot_intro q3 q25 11 q24 13 rfl rfl) _ _ (@Tropic.spot_intro q3 q25 12 _ 13 rfl rfl) (Tropic.Step.cost_lb q3 q24) (Tropic.Step.cmp_z _ _ _ _ q80) q37
     have q82 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 q25 _ q24 _ (@Tropic.spot_intro q3 q25 12 _ 13 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ q24 q30)) _ q81
     have q83 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q25 _ _ (@Tropic.Mag.ofOne q3 q25 _ (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl))) _ q82
     have q84 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl) _ _ (Tropic.spot_intro q3 q25 11 q24 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))) q11 _ q83
       (@Tropic.checked q3 q25 _ 13 rfl rfl)
     have q86 := Tropic.spot_intro q3 q25 13 (Scale.v ρ.L) 13 rfl rfl
     have q87 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q25 _ _ (@Tropic.Mag.ofOne q3 q25 _ (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl))) _ (@Tropic.Mag.plus q3 q25 _ _ (@Tropic.Mag.marked q3 q25 _ _ _
       (@Tropic.spot_intro q3 q25 14 _ 13 rfl rfl) (@Tropic.Mag.leftMark q3 _ _ q21 q32)) _ (@Tropic.Mag.weak q3 q25 _ q4 _ _ q86 _ _ (@Tropic.spot_intro q3 q25 14 _ 13 rfl rfl) (@Tropic.Step.cost_lb q3 _)
       (Tropic.Step.cmp_z _ _ _ _ q8) q37))
     have q88 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl) _ _ q86 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ (Settings.on_G q7.toSettings)))) q11 _ q87 (@Tropic.checked q3 q25 _ 13 rfl rfl)
     have q90 := fun (q1 : ¬Scale.Mod ρ.L (Slot.mu s)) => have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q25 0 q5 13 rfl rfl) _ _ q26 q1 q11 _ q61 q62 :); have q76 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q63 q69) q75 :); have q85 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q76 q79) q84 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q85 q88) :)
     exact Classical.byContradiction q90)
  ey₂_wide := by
    intro s p x h k e
    have h' := z.ey₂_wide h k e
    rw [← zone_double, HX.Obj.Sub.zone_inj] at h' ⊢
    (set_option backward.isDefEq.respectTransparency false in
     have q1 := double _ _ p (@Portal.Maps.ker _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@ev z ρ o F s x))
     have q2 := Rules.sub_eq (@Portal.Maps.ker _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@ey₂ z ρ o F s p x)) q1
     have q3 := Rules.and (@Rules.epi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@ey₂ z ρ o F s p x)) q2
     exact Sends.atHigh _ h' q3)
  roll_le_tray := by
    intro s p q h1 h2 h3 m
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1
     have qq1 := @TrayPage.roll_le_tray _ _ (@Pages.toTrayPage _ _ qqi1) _ _ _ h1 h2 h3 m
     have qq2 := Chassis.C._proof_2 z.toChassis
     have qq3 := Chassis.C._proof_2 ((KitParts.out o).toChassis)
     have qq4 := @Rules.sub_le _ _ _ _ _ _ _ _ _ _ (Obj.rollIm (Plates.Y₂ z s p) (Params.B z.toParams)) _ (Obj.rollIm (Plates.Y₂ (KitParts.out o) s p) (Params.B (KitParts.out o).toParams)) _ (@Portal.Gentle.roll _ _ _ _ _ _ _ _ _ _ _ _
       (@gentle_Y₂ z ρ o F s p) _ _ _ _ (@Portal.top _ _ _ _ _ _ _ _ _ _) (@fix_B z ρ o F)) (@tray z ρ o F s p q m)
     exact Sends.atHigh _ qq1 qq4)
  pour_surj := by
    intro s p q h1 h2 h3 m
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1
     have qq1 := @TrayPage.pour_surj _ _ (@Pages.toTrayPage _ _ qqi1) _ _ _ h1 h2 h3 m
     exact Sends.atHigh _ qq1 (@Rules.epi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@pour z ρ o F s p q m)))
  pour_ker := by
    intro s p q h1 h2 h3 m
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1
     have qq1 := @TrayPage.pour_ker _ _ (@Pages.toTrayPage _ _ qqi1) _ _ _ h1 h2 h3 m
     have qq2 := Chassis.C._proof_2 z.toChassis
     have qq3 := Chassis.C._proof_2 ((KitParts.out o).toChassis)
     have qq4 := @Rules.sub_eq _ _ _ _ _ _ _ _ _ _ _ (Obj.rollIm (Obj.Sub.obj (Plates.tray z s p q m)) (Params.B z.toParams)) _ (Obj.rollIm (Obj.Sub.obj (Plates.tray (KitParts.out o) s p q m)) (Params.B (KitParts.out o).toParams))
       (@Portal.Maps.ker _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@pour z ρ o F s p q m)) (@Portal.Gentle.roll _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Gentle.obj _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@gentle_Y₂ z ρ o F s p) (@tray z ρ o F s p q m)) _ _ _ _
       (@Portal.top _ _ _ _ _ _ _ _ _ _) (@fix_B z ρ o F))
     exact Sends.atHigh _ qq1 qq4)
  tray_unwind := by
    intro s p q h1 h2 h3
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1
     have qq1 := @TrayPage.tray_unwind _ _ (@Pages.toTrayPage _ _ qqi1) _ _ _ h1 h2 h3
     have qq2 := Chassis.C._proof_2 z.toChassis
     have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq4 := (KitParts.out o).toChassis
     have qq5 := Chassis.C._proof_2 qq4
     have qq6 := @tray z ρ o F s p q (Params.unwind z.toParams p q Mode.canon)
     have qq7 := Portal.Gentle.roll (@gentle_Y₂ z ρ o F s p) (@Portal.top _ _ _ _ _ _ _ _ _ _) (@Tune.Fix.half _ _ _ _ _ (@fix_B z ρ o F))
     have qq8 := @Rules.sub_eq _ _ _ _ _ _ _ _ _ _ _ (Obj.rollIm (Plates.Y₂ z s p) (Params.B z.toParams / 2)) (Plates.tray (KitParts.out o) s p q (Params.unwind qq4.toParams p q Mode.canon)) (Obj.rollIm (Plates.Y₂ (KitParts.out o) s p)
       (Params.B qq4.toParams / 2)) qq6 qq7
     exact Sends.atHigh _ qq1 qq8)
  tray_dim_mass := by
    intro s p q m h1 h2 h3 h4
    (focus (suffices qqq00 : (Scale.Mod ρ.L (Slot.mu s)) ∧ (Scale.Mod ρ.L (Params.fare z.toParams z.q (hnatCast q) * Slot.nu s)) from (by
        obtain ⟨qqq0, qqq01⟩ := qqq00
        set_option backward.isDefEq.respectTransparency false in
        rename_i qqi1
        have qq1 := @TrayPage.tray_dim_mass _ _ (@Pages.toTrayPage _ _ qqi1) _ _ _ _ h1 h2 h3 h4
        have qq2 := Tune.Fix.times (@Tune.Fix.half _ _ _ _ _ (@Tune.Fix.mul _ _ _ _ _ _ _ (@Tune.fix3 _ _ _) (@fix_B z ρ o F))) (@unit_mul z ρ o F _ _ (@Tune.fix_res _ _ _ _ qqq0))
        have qq3 := @unit_mul z ρ o F (Scale.res z.G (Params.fare z.toParams z.q (hnatCast q) * Slot.nu s)) (Scale.res (KitParts.out o).G (Params.fare (KitParts.out o).toParams (KitParts.out o).q (hnatCast q) * Slot.nu s))
          (@Tune.fix_res z.G _ F.tune _ qqq01)
        have qq4 := @span_cond _ _ _ (p = z.q) (Classical.propDecidable (p = z.q)) _ _ _ _ qq3 (@Tune.zero z.G ρ.L F.tune)
        have qq5 := Tune.Span.sub (Tune.Span.add qq2 (@cost z ρ o F s p m)) qq4
        have qq6 := Rules.span_eq (@Portal.Matches.dim _ _ _ _ _ _ _ _ _ _ _ _ (@tray z ρ o F s p q m)) qq5
        exact Sends.atHigh _ qq1 qq6); refine ⟨?_, ?_⟩))
    all_goals (first
               | (set_option backward.isDefEq.respectTransparency false in
                  have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let qq3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
                  let qq4 := Tropic.Step.two qq3
                  let qq5 := Tropic.Step.one qq3
                  have qq6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  let qq7 := (KitParts.out o).toParams
                  have qq8 := @Iff.mp _ (¬Tropic.Cmp qq3 qq4 (Scale.v ρ.L) qq5) (Iff.refl (¬Grow 2 (Scale.v qq7.G) 1)) (And.left (Settings.on_G qq7.toSettings))
                  have qq9 := Tropic.Step.cmp_link qq3 (Scale.v qq7.sharp) (Scale.v ρ.L) qq5 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ qq8)
                  let qq11 := Tropic.Step.zero qq3
                  have qq13 := fun (qq10 : Tropic.Good qq3 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq3 true true (Slot.t s)) (Tropic.Op.ltNot qq3 qq11 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero qq3
                    (Slot.t s) true qq10)
                  let qq15 := HB.ell (Slot.I s)
                  have qq17 := fun (qq14 : Tropic.Good qq3 false false qq15) => @Iff.mp (0 < qq15) (¬Tropic.Good qq3 true true qq15) (Tropic.Op.ltNot qq3 qq11 qq15) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero qq3 qq15 true qq14)
                  have qq18 := Tropic.Step.prod_nz qq3 (Slot.t s) qq15 (Slot.t s * Slot.ell s) rfl qq13 qq17
                  let qq19 := Params.slotCap qq7
                  let qq20 := Params.floorWide qq7
                  let qq21 := Scale.v (Params.d qq7)
                  let qq22 := z.toSettings
                  let qq23 := Scale.v qq22.h
                  let qq24 : (Tropic.Basis qq3) := { base := 13, env := Tropic.fork qq3 7 (Tropic.fork qq3 3 (Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => qq5) fun h => Slot.t s * Slot.ell s) (Tropic.fork qq3 2 (fun h => Slot.t s)
                                                       fun h => qq15)) (Tropic.fork qq3 5 (Tropic.fork qq3 4 (fun h => Tropic.Step.cost qq3 qq19) fun h => qq19) (Tropic.fork qq3 6 (fun h => qq20) fun h => Tropic.Step.cost qq3 qq20)))
                                                       (Tropic.fork qq3 11 (Tropic.fork qq3 9 (Tropic.fork qq3 8 (fun h => qq21) fun h => Tropic.Step.cost qq3 qq21) (Tropic.fork qq3 10 (fun h => qq22.bar) fun h => qq23)) (Tropic.fork qq3 13
                    (Tropic.fork qq3 12 (fun h => Tropic.Step.cost qq3 qq23) fun h => Scale.v ρ.L) (Tropic.fork qq3 14 (fun h => Tropic.Step.cost qq3 (Scale.v ρ.L)) (Tropic.fork qq3 15 (fun h => Tropic.Op.sub qq3 (Slot.t s) qq19) fun h =>
                    Tropic.Op.sub qq3 qq5 qq15)))) }
                  have qq25 := Tropic.spot_intro qq3 qq24 2 (Slot.t s) 13 rfl rfl
                  have qq26 := Tropic.spot_intro qq3 qq24 1 (Slot.t s * Slot.ell s) 13 rfl rfl
                  have qq27 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Slot.t s * Slot.ell s)
                  have qq28 := Tropic.Mag.ofMul _ _ _ _ qq25 _ _ (Tropic.spot_intro qq3 qq24 3 qq15 13 rfl rfl) _ _ qq26 qq27 qq18
                  have qq29 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join qq3 (Tropic.Mag.join qq3 (Tropic.Mag.join qq3 (Tropic.Mag.join qq3 (Tropic.Mag.join qq3 (Scale.v ρ.L) qq19) qq20) qq21) (Scale.v qq22.r)) qq23) _ qq28
                  have qq30 := Tropic.Mag.rootMark qq3 (Tropic.Mag.join qq3 (Tropic.Mag.join qq3 (Tropic.Mag.join qq3 (Tropic.Mag.join qq3 (Tropic.Mag.join qq3 (Scale.v ρ.L) qq19) qq20) qq21) (Scale.v qq22.r)) qq23)
                  have qq31 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq30)
                  have qq32 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq31)
                  have qq33 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq3 qq24 4 _ 13 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ qq32)
                  let qq34 := Scale.v qq22.u
                  have qq35 := @Iff.mp _ (¬Tropic.Cmp qq3 qq34 qq19 qq5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap qq7)))
                  have qq36 := Tropic.spot_intro qq3 qq24 4 (Tropic.Step.cost qq3 qq19) 13 rfl rfl
                  have qq37 := Tropic.Mag.twoMark qq3 (Tropic.Mag.join qq3 (Tropic.Mag.join qq3 (Tropic.Mag.join qq3 (Tropic.Mag.join qq3 (Tropic.Mag.join qq3 (Scale.v ρ.L) qq19) qq20) qq21) (Scale.v qq22.r)) qq23)
                  have qq38 := Tropic.Mag.weak _ _ _ qq4 _ _ (Tropic.spot_intro qq3 qq24 5 qq19 13 rfl rfl) _ _ qq36 (Tropic.Step.cost_lb qq3 qq19) (Tropic.Step.cmp_z _ _ _ _ qq35) qq37
                  have qq41 := Tropic.spot_intro qq3 qq24 15 (Tropic.Op.sub qq3 (Slot.t s) qq19) 13 rfl rfl
                  have qq42 := @Iff.mp _ (Tropic.Good qq3 true true (Tropic.Op.sub qq3 (Slot.t s) qq19)) (Tropic.Op.leSub qq3 (Slot.t s) qq19) (@And.right _ _ (@And.right _ _ h1))
                  have qq43 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ qq41 qq42
                  have qq47 := fun (qq39 : ¬Tropic.Promo qq3 true (Slot.t s) qq19) => have qq40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq3 qq24 5 qq19 13 rfl rfl) qq39 :); have qq44 := (Tropic.Lin.plus _ _ _ _
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) qq40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) qq43 :); have qq45 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq3 qq24 _ _ _
                    (@Tropic.Lin.radd qq3 qq24 _ _ (@Tropic.spot_intro qq3 qq24 15 _ 13 rfl rfl) qq19 _ (Tropic.spot_intro qq3 qq24 5 qq19 13 rfl rfl) _ _ qq25 (@Tropic.Op.subRow qq3 _ qq19))) _ qq44 :);
                    (Tropic.Lin.finish qq3 qq24 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 13 2)) qq25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 15)) (Tropic.Pack.spot (Nat.pow 13 5)))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))))) qq45 0
                       (@Tropic.checked qq3 qq24 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq3 qq11 (Slot.t s)) (Slot.t_pos s)) :)
                  have qq48 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq47)
                  have qq49 := Tropic.Mag.weak _ _ _ qq4 _ _ qq25 _ _ (Tropic.spot_intro qq3 qq24 5 qq19 13 rfl rfl) qq48 qq13 qq37
                  have qq51 := Tropic.Lin.ofZero _ _ true qq15 _ (@Tropic.Lin.rzNeg qq3 qq24 _ (@Tropic.Lin.radd qq3 qq24 _ _ (@Tropic.spot_intro qq3 qq24 16 _ 13 rfl rfl) qq15 _ (Tropic.spot_intro qq3 qq24 3 qq15 13 rfl rfl) qq5 _
                    (Tropic.spot_intro qq3 qq24 0 qq5 13 rfl rfl) (@Tropic.Op.subRow qq3 qq5 qq15)))
                  have qq55 := fun (qq53 : ¬Tropic.Good qq3 true false (Tropic.Op.sub qq3 qq5 qq15)) => @Iff.mp (qq15 < 1) _ (Tropic.Op.ltNot qq3 qq15 qq5) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub qq3 qq5 qq15)
                    (@Tropic.Step.sign_cover qq3 _ qq53))
                  have qq56 := Tropic.Lin.ofGood _ _ _ qq15 _ _ _ (@Tropic.spot_intro qq3 qq24 16 _ 13 rfl rfl) (Classical.byContradiction qq55)
                  have qq59 := fun (qq50 : ¬Tropic.Cmp qq3 qq4 qq15 qq5) => have qq52 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq3 qq24 0 qq5 13 rfl rfl) qq50 :); have qq57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 13 0))) qq52 (Tropic.Pack.spot (Nat.pow 13 16)) qq56 :);
                    (Tropic.Lin.finish qq3 qq24 true qq15 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro qq3 qq24 3 qq15 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 13 16)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 16))))
                       (Tropic.Lin.plus _ _ _ _ _ qq51 _ qq57) 0 (@Tropic.checked qq3 qq24 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq3 qq11 qq15) (HB.ell_pos (Slot.I s))) :)
                  have qq60 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq3 qq24 3 qq15 13 rfl rfl) _ _ (Tropic.spot_intro qq3 qq24 0 qq5 13 rfl rfl) (Classical.byContradiction qq59) qq17 qq37
                  have qq61 := Tropic.Mag.plus _ _ _ _ qq38 _ (Tropic.Mag.plus _ _ _ _ qq49 _ qq60)
                  have qq62 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq29 _ qq33) _ qq61
                  have qq63 := Tropic.checked qq3 qq24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                  have qq65 := @Iff.mp _ (¬Tropic.Cmp qq3 qq19 qq20 qq5) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap qq7)))
                  have qq66 := @Iff.mp _ (¬Tropic.Cmp qq3 qq34 qq20 qq5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide qq7)))
                  have qq67 := Tropic.Mag.weak _ _ _ qq4 _ _ (Tropic.spot_intro qq3 qq24 6 qq20 13 rfl rfl) _ _ (@Tropic.spot_intro qq3 qq24 7 _ 13 rfl rfl) (Tropic.Step.cost_lb qq3 qq20) (Tropic.Step.cmp_z _ _ _ _ qq66) qq37
                  have qq68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq3 qq24 _ qq20 _ (@Tropic.spot_intro qq3 qq24 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark qq3 _ _ qq20 (Tropic.Mag.leftMark _ _ _ _ qq31))) _ qq67
                  have qq69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq3 qq24 _ _ (@Tropic.Mag.ofOne qq3 qq24 _ (Tropic.spot_intro qq3 qq24 0 qq5 13 rfl rfl))) _ qq68
                  have qq70 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq3 qq24 0 qq5 13 rfl rfl) _ _ (Tropic.spot_intro qq3 qq24 6 qq20 13 rfl rfl) qq65 qq9 _ qq69 (@Tropic.checked qq3 qq24 _ 13 rfl rfl)
                  have qq71 := @Iff.mp _ (¬Tropic.Cmp qq3 qq20 qq21 qq5) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide qq7)))
                  have qq72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq3 qq24 _ _ (@Tropic.Mag.ofOne qq3 qq24 _ (Tropic.spot_intro qq3 qq24 0 qq5 13 rfl rfl))) _ (@Tropic.Mag.plus qq3 qq24 _ _ (@Tropic.Mag.marked qq3 qq24 _ qq21 _
                    (@Tropic.spot_intro qq3 qq24 9 _ 13 rfl rfl) (@Tropic.Mag.rightMark qq3 _ _ qq21 qq31)) _ (@Tropic.Mag.weak qq3 qq24 _ qq4 qq21 _ (Tropic.spot_intro qq3 qq24 8 qq21 13 rfl rfl) _ _
                    (@Tropic.spot_intro qq3 qq24 9 _ 13 rfl rfl) (@Tropic.Step.cost_lb qq3 qq21) (@Tropic.Step.cmp_z qq3 qq20 qq21 qq5 qq71) qq37))
                  have qq73 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq3 qq24 0 qq5 13 rfl rfl) _ _ (Tropic.spot_intro qq3 qq24 8 qq21 13 rfl rfl) qq71 qq9 _ qq72 (@Tropic.checked qq3 qq24 _ 13 rfl rfl)
                  have qq75 := @Iff.mp _ (¬Tropic.Cmp qq3 qq34 qq22.bar qq5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps _)))
                  have qq76 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq3 qq24 10 _ 13 rfl rfl) _ _ (Tropic.spot_intro qq3 qq24 0 qq5 13 rfl rfl) (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ qq75)
                    (@Tropic.Mag.rightMark qq3 _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq30))
                  have qq77 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq3 qq24 0 qq5 13 rfl rfl) _ _ (@Tropic.spot_intro qq3 qq24 10 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d qq7))) qq9 _ qq76
                    (@Tropic.checked qq3 qq24 _ 13 rfl rfl)
                  have qq78 := @Iff.mp _ (¬Tropic.Cmp qq3 (Scale.v qq22.r) qq23 qq5) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
                  have qq79 := Tropic.Mag.weak _ _ _ qq4 _ _ (Tropic.spot_intro qq3 qq24 11 qq23 13 rfl rfl) _ _ (@Tropic.spot_intro qq3 qq24 12 _ 13 rfl rfl) (Tropic.Step.cost_lb qq3 qq23) (Tropic.Step.cmp_z _ _ _ _ qq78) qq37
                  have qq80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq3 qq24 _ qq23 _ (@Tropic.spot_intro qq3 qq24 12 _ 13 rfl rfl) (@Tropic.Mag.rightMark qq3 _ _ qq23 qq30)) _ qq79
                  have qq81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq3 qq24 _ _ (@Tropic.Mag.ofOne qq3 qq24 _ (Tropic.spot_intro qq3 qq24 0 qq5 13 rfl rfl))) _ qq80
                  have qq82 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq3 qq24 0 qq5 13 rfl rfl) _ _ (Tropic.spot_intro qq3 qq24 11 qq23 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))) qq9 _ qq81
                    (@Tropic.checked qq3 qq24 _ 13 rfl rfl)
                  have qq84 := Tropic.spot_intro qq3 qq24 13 (Scale.v ρ.L) 13 rfl rfl
                  have qq85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq3 qq24 _ _ (@Tropic.Mag.ofOne qq3 qq24 _ (Tropic.spot_intro qq3 qq24 0 qq5 13 rfl rfl))) _ (@Tropic.Mag.plus qq3 qq24 _ _ (@Tropic.Mag.marked qq3 qq24 _ _ _
                    (@Tropic.spot_intro qq3 qq24 14 _ 13 rfl rfl) (@Tropic.Mag.leftMark qq3 _ _ qq19 qq32)) _ (@Tropic.Mag.weak qq3 qq24 _ qq4 _ _ qq84 _ _ (@Tropic.spot_intro qq3 qq24 14 _ 13 rfl rfl) (@Tropic.Step.cost_lb qq3 _)
                    (Tropic.Step.cmp_z _ _ _ _ qq8) qq37))
                  have qq86 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq3 qq24 0 qq5 13 rfl rfl) _ _ qq84 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ (Settings.on_G qq7.toSettings)))) qq9 _ qq85
                    (@Tropic.checked qq3 qq24 _ 13 rfl rfl)
                  have qq88 := fun (qq1 : ¬Scale.Mod ρ.L (Slot.mu s)) => have qq64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq3 qq24 0 qq5 13 rfl rfl) _ _ qq26 qq1 qq9 _ qq62 qq63 :); have qq74 := (Tropic.Mag.joinOut _ _ _ _
                    (Tropic.Mag.joinOut _ _ _ _ qq64 qq70) qq73 :); have qq83 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq74 qq77) qq82 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq83 qq86) :)
                  exact Classical.byContradiction qq88)
               | (set_option backward.isDefEq.respectTransparency false in
                  let qq2 := z.toSettings
                  let qq3 := qq2.q
                  let qq4 := Params.fare z.toParams qq3 (hnatCast q) * Slot.nu s
                  have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let qq6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
                  let qq7 := Tropic.Step.two qq6
                  let qq8 := Scale.v ρ.L
                  let qq9 := Tropic.Step.one qq6
                  have qq10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  let qq11 := (KitParts.out o).toParams
                  have qq12 := @Iff.mp _ (¬Tropic.Cmp qq6 qq7 qq8 qq9) (Iff.refl (¬Grow 2 (Scale.v qq11.G) 1)) (And.left (Settings.on_G qq11.toSettings))
                  have qq13 := And.right (@And.right _ _ (Settings.on_G qq11.toSettings))
                  have qq14 := Tropic.Step.cmp_link qq6 (Scale.v qq2.sharp) qq8 qq9 qq13 (Tropic.Step.cmp_z _ _ _ _ qq12)
                  let qq15 := Scale.v qq2.u
                  let qq16 := Scale.v (Params.d qq11)
                  let qq17 := Scale.v qq2.h
                  let qq18 := Params.slotCap qq11
                  let qq19 := Params.floorWide qq11
                  let qq20 := Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 qq8 qq15) qq16) (Scale.v qq2.r)) qq17) qq18) qq19
                  let qq21 : (Hy ℝ) := hintCast (hnatCast q)
                  let qq22 := HPrime.log qq3
                  let qq23 := qq21 * qq22
                  let qq24 : (Hy ℝ) := hnatCast qq2.n
                  let qq25 := HB.ell (Slot.I s)
                  let qq26 := Slot.t s * Slot.ell s
                  let qq27 := (Slot.a s)⁻¹
                  let qq28 := Slot.mu s / Slot.a s
                  let qq29 := Tropic.Op.sub qq6 (Slot.nu s) qq28
                  let qq30 := HB.b (Slot.I s)
                  let qq31 := HB.a (Slot.I s)
                  let qq32 : (Tropic.Basis qq6) := { base := 43, env := Tropic.fork qq6 16 (Tropic.fork qq6 7 (Tropic.fork qq6 3 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq9) fun h => qq4) (Tropic.fork qq6 2 (fun h => qq21) fun h =>
                                                       qq22)) (Tropic.fork qq6 5 (Tropic.fork qq6 4 (fun h => qq23) fun h => Tropic.Op.inv qq6 qq24) (Tropic.fork qq6 6 (fun h => qq23 / qq24) fun h => Slot.nu s))) (Tropic.fork qq6 11
                                                       (Tropic.fork qq6 9 (Tropic.fork qq6 8 (fun h => qq21 / hnatCast qq11.n) fun h => Slot.t s) (Tropic.fork qq6 10 (fun h => qq25) fun h => qq26)) (Tropic.fork qq6 13 (Tropic.fork qq6 12
                                                       (fun h => qq27) fun h => qq28) (Tropic.fork qq6 14 (fun h => Tropic.Step.cost qq6 qq18) (Tropic.fork qq6 15 (fun h => qq18) fun h => qq29))))) (Tropic.fork qq6 24 (Tropic.fork qq6 20
                    (Tropic.fork qq6 18 (Tropic.fork qq6 17 (fun h => qq16) fun h => Tropic.Step.cost qq6 qq16) (Tropic.fork qq6 19 (fun h => qq2.bar) fun h => qq17)) (Tropic.fork qq6 22 (Tropic.fork qq6 21 (fun h =>
                    Tropic.Step.cost qq6 qq17) fun h => qq8) (Tropic.fork qq6 23 (fun h => Tropic.Step.cost qq6 qq8) fun h => qq19))) (Tropic.fork qq6 28 (Tropic.fork qq6 26 (Tropic.fork qq6 25 (fun h => Tropic.Step.cost qq6 qq19) fun h =>
                    Tropic.Op.sub qq6 qq27 qq18) (Tropic.fork qq6 27 (fun h => Tropic.Op.sub qq6 (Slot.t s) qq18) fun h => Tropic.Op.sub qq6 qq9 qq25)) (Tropic.fork qq6 30 (Tropic.fork qq6 29 (fun h => Tropic.Op.sub qq6
                    (Slot.mu s / Slot.b s) (Slot.nu s)) fun h => Slot.mu s / Slot.b s) (Tropic.fork qq6 31 (fun h => Tropic.Op.sub qq6 qq30 qq31) (Tropic.fork qq6 32 (fun h => qq31) fun h => qq30))))) }
                  have qq33 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq6 qq32 0 qq9 43 rfl rfl)
                  have qq34 := Tropic.Mag.ofUnit _ _ qq20 _ (Tropic.Mag.negUnit _ _ _ qq33)
                  have qq48 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark qq6 qq20 _ qq18 (@Tropic.Mag.leftMark qq6 qq20 _ qq19 (@Tropic.Mag.rootMark qq6 qq20)))
                  have qq49 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq48)
                  have qq55 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v qq2.sharp) qq24 (hnatCast qq2.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
                  have qq57 := fun (qq54 : Tropic.Good qq6 false false (Tropic.Op.inv qq6 qq24)) => have qq56 := (Iff.mp (@Tropic.Step.inv_good qq6 qq24 _ rfl _ _) qq54 :); (Tropic.Step.cmp_z _ _ _ _ qq55 qq56 :)
                  have qq61 := Tropic.spot_intro qq6 qq32 9 (Slot.t s) 43 rfl rfl
                  let qq63 := Tropic.Step.zero qq6
                  have qq65 := fun (qq62 : Tropic.Good qq6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq6 true true (Slot.t s)) (Tropic.Op.ltNot qq6 qq63 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero qq6
                    (Slot.t s) true qq62)
                  have qq68 := fun (qq66 : Tropic.Good qq6 false false qq25) => @Iff.mp (0 < qq25) (¬Tropic.Good qq6 true true qq25) (Tropic.Op.ltNot qq6 qq63 qq25) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero qq6 qq25 true qq66)
                  have qq69 := Tropic.Step.prod_nz qq6 (Slot.t s) qq25 qq26 rfl qq65 qq68
                  have qq70 := Tropic.Mag.ofMul _ _ _ _ qq61 _ _ (Tropic.spot_intro qq6 qq32 10 qq25 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq32 11 qq26 43 rfl rfl) rfl qq69
                  have qq76 := fun (qq74 : Tropic.Good qq6 false false qq27) => @Iff.mp (0 < qq31) (¬Tropic.Good qq6 true true qq31) (Tropic.Op.ltNot qq6 qq63 qq31) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                    (@Tropic.Step.inv_good qq6 qq31 qq27 rfl _ _) (@Tropic.Step.of_zero qq6 qq27 _ qq74))
                  have qq77 := Tropic.Step.prod_nz qq6 qq26 qq27 qq28 (Tropic.Op.divRow qq6 qq26 qq31) qq69 qq76
                  have qq78 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq6 qq32 11 qq26 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq32 12 qq27 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq32 13 qq28 43 rfl rfl)
                    (Tropic.Op.divRow qq6 qq26 qq31) qq77
                  have qq79 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq6 qq32 14 _ 43 rfl rfl) (@Tropic.Mag.rightMark qq6 qq20 _ qq18 (@Tropic.Mag.leftMark qq6 qq20 _ qq19 (@Tropic.Mag.rootMark qq6 qq20)))
                  have qq80 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq20 _ qq78) _ (Tropic.Mag.times _ _ _ _ qq79 2)
                  have qq81 := @Iff.mp _ (¬Tropic.Cmp qq6 qq15 qq18 qq9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap qq11)))
                  have qq82 := Tropic.Mag.weak _ _ _ qq7 _ _ (Tropic.spot_intro qq6 qq32 15 qq18 43 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq32 14 _ 43 rfl rfl) (Tropic.Step.cost_lb qq6 qq18) (Tropic.Step.cmp_z _ _ _ _ qq81)
                    (Tropic.Mag.twoMark qq6 qq20)
                  have qq83 := Tropic.spot_intro qq6 qq32 7 (Slot.nu s) 43 rfl rfl
                  have qq85 := Tropic.Lin.ofZero _ _ false (Slot.nu s) _ (@Tropic.Lin.rzNeg qq6 qq32 _ (@Tropic.Lin.radd qq6 qq32 qq29 _ (Tropic.spot_intro qq6 qq32 16 qq29 43 rfl rfl) qq28 _
                    (Tropic.spot_intro qq6 qq32 13 qq28 43 rfl rfl) _ _ qq83 (@Tropic.Op.subRow qq6 _ qq28)))
                  have qq96 := Tropic.spot_intro qq6 qq32 26 (Tropic.Op.sub qq6 qq27 qq18) 43 rfl rfl
                  have qq97 := @Iff.mp _ (Tropic.Good qq6 true true (Tropic.Op.sub qq6 qq27 qq18)) (Tropic.Op.leSub qq6 qq27 qq18) (@And.left _ _ (@And.right _ _ h1))
                  have qq102 := fun (qq100 : Tropic.Good qq6 true true qq27) => @Iff.mp (0 < qq31) (¬Tropic.Good qq6 true true qq31) (Tropic.Op.ltNot qq6 qq63 qq31) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                    (@Tropic.Step.inv_good qq6 qq31 qq27 rfl _ _) qq100)
                  have qq104 := fun (qq94 : ¬Tropic.Promo qq6 true qq27 qq18) => have qq95 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq32 15 qq18 43 rfl rfl) qq94 :); have qq98 := (Tropic.Lin.plus _ _ _ _
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))) qq95 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26))) (Tropic.Lin.ofGood _ _ _ qq27 _ _ _ qq96 qq97) :); have qq99 := (Tropic.Lin.plus _ _ _ _ _
                    (@Tropic.Lin.ofZero qq6 qq32 _ qq27 _ (@Tropic.Lin.radd qq6 qq32 _ _ (@Tropic.spot_intro qq6 qq32 26 _ 43 rfl rfl) qq18 _ (Tropic.spot_intro qq6 qq32 15 qq18 43 rfl rfl) qq27 _
                    (Tropic.spot_intro qq6 qq32 12 qq27 43 rfl rfl) (@Tropic.Op.subRow qq6 qq27 qq18))) _ qq98 :);
                    (Tropic.Lin.finish qq6 qq32 true qq27 true (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.spot_intro qq6 qq32 12 qq27 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 26))
                       (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 43 26))))) qq99 0 (@Tropic.checked qq6 qq32 _ 43 rfl rfl) qq102 :)
                  have qq105 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq104)
                  have qq106 := Tropic.Mag.weak _ _ _ qq7 _ _ (Tropic.spot_intro qq6 qq32 12 qq27 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq32 15 qq18 43 rfl rfl) qq105 qq76 (Tropic.Mag.twoMark qq6 qq20)
                  have qq109 := Tropic.spot_intro qq6 qq32 27 (Tropic.Op.sub qq6 (Slot.t s) qq18) 43 rfl rfl
                  have qq110 := @Iff.mp _ (Tropic.Good qq6 true true (Tropic.Op.sub qq6 (Slot.t s) qq18)) (Tropic.Op.leSub qq6 (Slot.t s) qq18) (@And.right _ _ (@And.right _ _ h1))
                  have qq111 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ qq109 qq110
                  have qq115 := fun (qq107 : ¬Tropic.Cmp qq6 qq7 (Slot.t s) qq18) => have qq108 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq32 15 qq18 43 rfl rfl) qq107 :); have qq112 := (Tropic.Lin.plus _ _ _ _
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))) qq108 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27))) qq111 :); have qq113 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 qq32 _ _ _
                    (@Tropic.Lin.radd qq6 qq32 _ _ (@Tropic.spot_intro qq6 qq32 27 _ 43 rfl rfl) qq18 _ (Tropic.spot_intro qq6 qq32 15 qq18 43 rfl rfl) _ _ qq61 (@Tropic.Op.subRow qq6 _ qq18))) _ qq112 :);
                    (Tropic.Lin.finish qq6 qq32 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 43 9)) qq61 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 27)) (Tropic.Pack.spot (Nat.pow 43 15)))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27))))) qq113 0
                       (@Tropic.checked qq6 qq32 _ 43 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq6 qq63 (Slot.t s)) (Slot.t_pos s)) :)
                  have qq116 := Tropic.Mag.weak _ _ _ _ _ _ qq61 _ _ (Tropic.spot_intro qq6 qq32 15 qq18 43 rfl rfl) (Classical.byContradiction qq115) qq65 (Tropic.Mag.twoMark qq6 qq20)
                  have qq118 := Tropic.Lin.ofZero _ _ true qq25 _ (@Tropic.Lin.rzNeg qq6 qq32 _ (@Tropic.Lin.radd qq6 qq32 _ _ (@Tropic.spot_intro qq6 qq32 28 _ 43 rfl rfl) qq25 _ (Tropic.spot_intro qq6 qq32 10 qq25 43 rfl rfl) qq9 _
                    (Tropic.spot_intro qq6 qq32 0 qq9 43 rfl rfl) (@Tropic.Op.subRow qq6 qq9 qq25)))
                  have qq122 := fun (qq120 : ¬Tropic.Good qq6 true false (Tropic.Op.sub qq6 qq9 qq25)) => @Iff.mp (qq25 < 1) _ (Tropic.Op.ltNot qq6 qq25 qq9) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub qq6 qq9 qq25)
                    (@Tropic.Step.sign_cover qq6 _ qq120))
                  have qq123 := Tropic.Lin.ofGood _ _ _ qq25 _ _ _ (@Tropic.spot_intro qq6 qq32 28 _ 43 rfl rfl) (Classical.byContradiction qq122)
                  have qq126 := fun (qq117 : ¬Tropic.Cmp qq6 qq7 qq25 qq9) => have qq119 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq32 0 qq9 43 rfl rfl) qq117 :); have qq124 := (Tropic.Lin.plus _ _ _ _
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) qq119 (Tropic.Pack.spot (Nat.pow 43 28)) qq123 :);
                    (Tropic.Lin.finish qq6 qq32 true qq25 true (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.spot_intro qq6 qq32 10 qq25 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 43 28)) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.spot (Nat.pow 43 28))))
                       (Tropic.Lin.plus _ _ _ _ _ qq118 _ qq124) 0 (@Tropic.checked qq6 qq32 _ 43 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq6 qq63 qq25) (HB.ell_pos (Slot.I s))) :)
                  have qq127 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq32 10 qq25 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq32 0 qq9 43 rfl rfl) (Classical.byContradiction qq126) qq68 (Tropic.Mag.twoMark qq6 qq20)
                  have qq131 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq6 qq32 18 _ 43 rfl rfl) (@Tropic.Mag.rightMark qq6 qq20 _ qq16 (Tropic.Mag.leftMark _ _ _ _ qq48))
                  have qq132 := @Iff.mp _ (¬Tropic.Cmp qq6 qq19 qq16 qq9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide qq11)))
                  have qq133 := Tropic.Mag.weak _ _ _ qq7 _ _ (Tropic.spot_intro qq6 qq32 17 qq16 43 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq32 18 _ 43 rfl rfl) (Tropic.Step.cost_lb qq6 qq16) (Tropic.Step.cmp_z _ _ _ _ qq132)
                    (Tropic.Mag.twoMark qq6 qq20)
                  have qq134 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq20 _ qq33) _ (Tropic.Mag.plus _ _ _ _ qq131 _ qq133)
                  have qq135 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq32 0 qq9 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq32 17 qq16 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Params.gaps_d qq11))) qq14 _ qq134
                    (@Tropic.checked qq6 qq32 _ 43 rfl rfl)
                  have qq136 := @Iff.mp _ (¬Tropic.Cmp qq6 qq15 qq2.bar qq9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps _)))
                  have qq137 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq6 qq32 19 _ 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq32 0 qq9 43 rfl rfl) (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ qq136)
                    (@Tropic.Mag.rightMark qq6 qq20 _ _ qq48)
                  have qq138 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq32 0 qq9 43 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq32 19 _ 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d qq11))) qq14 _ qq137
                    (@Tropic.checked qq6 qq32 _ 43 rfl rfl)
                  have qq140 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark qq6 qq20 _ qq18 (@Tropic.Mag.leftMark qq6 qq20 _ qq19 (@Tropic.Mag.rootMark qq6 qq20)))
                  have qq141 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq6 qq32 21 _ 43 rfl rfl) qq140
                  have qq142 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v qq2.r) qq17 qq9) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
                  have qq143 := Tropic.Mag.weak _ _ _ qq7 _ _ (Tropic.spot_intro qq6 qq32 20 qq17 43 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq32 21 _ 43 rfl rfl) (Tropic.Step.cost_lb qq6 qq17) (Tropic.Step.cmp_z _ _ _ _ qq142)
                    (Tropic.Mag.twoMark qq6 qq20)
                  have qq144 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq20 _ qq33) _ (Tropic.Mag.plus _ _ _ _ qq141 _ qq143)
                  have qq145 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq32 0 qq9 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq32 20 qq17 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))) qq14 _ qq144
                    (@Tropic.checked qq6 qq32 _ 43 rfl rfl)
                  have qq146 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq20 _ qq33) _ (@Tropic.Mag.plus qq6 qq32 qq20 _ (@Tropic.Mag.marked qq6 qq32 qq20 qq8 _ (@Tropic.spot_intro qq6 qq32 23 _ 43 rfl rfl)
                    (@Tropic.Mag.leftMark qq6 qq20 qq8 qq15 qq49)) _ (@Tropic.Mag.weak qq6 qq32 qq20 qq7 qq8 _ (Tropic.spot_intro qq6 qq32 22 qq8 43 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq32 23 _ 43 rfl rfl) (@Tropic.Step.cost_lb qq6 qq8)
                    (Tropic.Step.cmp_z _ _ _ _ qq12) (Tropic.Mag.twoMark qq6 qq20)))
                  have qq147 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq32 0 qq9 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq32 22 qq8 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _
                    (Settings.on_G qq11.toSettings)))) qq14 _ qq146 (@Tropic.checked qq6 qq32 _ 43 rfl rfl)
                  have qq149 := @Iff.mp _ (¬Tropic.Cmp qq6 qq18 qq19 qq9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap qq11)))
                  have qq150 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq6 qq32 25 _ 43 rfl rfl) (@Tropic.Mag.rightMark qq6 qq20 _ qq19 (@Tropic.Mag.rootMark qq6 qq20))
                  have qq151 := @Iff.mp _ (¬Tropic.Cmp qq6 qq15 qq19 qq9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide qq11)))
                  have qq152 := Tropic.Mag.weak _ _ _ qq7 _ _ (Tropic.spot_intro qq6 qq32 24 qq19 43 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq32 25 _ 43 rfl rfl) (Tropic.Step.cost_lb qq6 qq19) (Tropic.Step.cmp_z _ _ _ _ qq151)
                    (Tropic.Mag.twoMark qq6 qq20)
                  have qq153 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq20 _ qq33) _ (Tropic.Mag.plus _ _ _ _ qq150 _ qq152)
                  have qq154 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq32 0 qq9 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq32 24 qq19 43 rfl rfl) qq149 qq14 _ qq153 (@Tropic.checked qq6 qq32 _ 43 rfl rfl)
                  have qq165 := Tropic.Lin.ofZero _ _ true qq29 _ (@Tropic.Lin.rzPlus qq6 qq32 _ (@Tropic.Lin.radd qq6 qq32 _ _ (@Tropic.spot_intro qq6 qq32 29 _ 43 rfl rfl) _ _ qq83 _ _ (@Tropic.spot_intro qq6 qq32 30 _ 43 rfl rfl)
                    (@Tropic.Op.subRow qq6 _ _)) _ (@Tropic.Lin.radd qq6 qq32 qq29 _ (Tropic.spot_intro qq6 qq32 16 qq29 43 rfl rfl) qq28 _ (Tropic.spot_intro qq6 qq32 13 qq28 43 rfl rfl) _ _ qq83 (@Tropic.Op.subRow qq6 _ qq28)))
                  have qq166 := Tropic.spot_intro qq6 qq32 30 (Slot.mu s / Slot.b s) 43 rfl rfl
                  have qq170 := fun (qq168 : ¬Tropic.Good qq6 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq6 true true (Slot.t s)) (Tropic.Op.ltNot qq6 qq63 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ qq168)
                  have qq173 := fun (qq171 : ¬Tropic.Good qq6 true false qq25) => @Iff.mp (0 < qq25) (¬Tropic.Good qq6 true true qq25) (Tropic.Op.ltNot qq6 qq63 qq25) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ qq171)
                  have qq174 := Tropic.Step.prod_sign qq6 (Slot.t s) qq25 qq26 rfl false false (Classical.byContradiction qq170) (Classical.byContradiction qq173)
                  let qq175 := Tropic.Op.inv qq6 qq30
                  have qq176 := Tropic.Step.inv_good qq6 qq30 qq175 rfl true false
                  have qq178 := Tropic.Lin.ofZero _ _ true qq30 _ (@Tropic.Lin.rzNeg qq6 qq32 _ (@Tropic.Lin.radd qq6 qq32 _ _ (@Tropic.spot_intro qq6 qq32 31 _ 43 rfl rfl) qq31 _ (@Tropic.spot_intro qq6 qq32 32 qq31 43 rfl rfl) qq30 _
                    (Tropic.spot_intro qq6 qq32 33 qq30 43 rfl rfl) (@Tropic.Op.subRow qq6 qq30 qq31)))
                  have qq179 := Tropic.Step.inv_good qq6 qq31 qq27 rfl true false
                  have qq182 := fun (qq180 : ¬Tropic.Good qq6 true false qq27) => @Iff.mp (0 < qq31) (¬Tropic.Good qq6 true true qq31) (Tropic.Op.ltNot qq6 qq63 qq31) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                    (@Tropic.Step.inv_good qq6 qq31 qq27 rfl _ _) (@Tropic.Step.sign_cover qq6 qq27 qq180))
                  have qq183 := Tropic.Lin.ofGood _ _ _ qq30 _ _ _ (Tropic.spot_intro qq6 qq32 32 qq31 43 rfl rfl) (Iff.mp qq179 (Classical.byContradiction qq182))
                  have qq186 := fun (qq184 : ¬Tropic.Good qq6 true false (Tropic.Op.sub qq6 qq30 qq31)) => Iff.mp (Tropic.Op.ltNot qq6 qq31 qq30) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub qq6 qq30 qq31)
                    (@Tropic.Step.sign_cover qq6 _ qq184))
                  have qq187 := Tropic.Lin.ofGood _ _ _ qq30 _ _ _ (@Tropic.spot_intro qq6 qq32 31 _ 43 rfl rfl) (Classical.byContradiction qq186)
                  have qq188 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 32)) qq183 (Tropic.Pack.spot (Nat.pow 43 31)) qq187
                  have qq190 := fun (qq177 : ¬Tropic.Good qq6 true false qq30) => Tropic.Lin.finish qq6 qq32 true qq30 false (Tropic.Pack.spot (Nat.pow 43 33)) (Tropic.spot_intro qq6 qq32 33 qq30 43 rfl rfl) (Tropic.Pack.plus
                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 31)) (Tropic.Pack.spot (Nat.pow 43 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 33))))) (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 43 32)) (Tropic.Pack.spot (Nat.pow 43 31)))) (Tropic.Lin.plus _ _ _ _ _ qq178 _ qq188) 0 (@Tropic.checked qq6 qq32 _ 43 rfl rfl) qq177
                  have qq191 := Tropic.Step.prod_sign qq6 qq26 qq175 (Slot.mu s / Slot.b s) (Tropic.Op.divRow qq6 qq26 qq30) false false qq174 (Iff.mpr qq176 (Classical.byContradiction qq190))
                  have qq192 := fun (qq167 : Tropic.Promo qq6 false qq29 (Slot.mu s / Slot.b s)) => Tropic.Step.promo_sign _ _ _ _ qq167 qq191
                  have qq193 := Tropic.Lin.plus _ _ _ _ _ qq165 (Tropic.Pack.spot (Nat.pow 43 30)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq166 qq192)
                  have qq194 := Tropic.spot_intro qq6 qq32 29 (Tropic.Op.sub qq6 (Slot.mu s / Slot.b s) (Slot.nu s)) 43 rfl rfl
                  have qq195 := Tropic.Op.leSub qq6 (Slot.mu s / Slot.b s) (Slot.nu s)
                  have qq196 := @Iff.mp _ (Tropic.Good qq6 true true (Tropic.Op.sub qq6 (Slot.mu s / Slot.b s) (Slot.nu s))) qq195 (And.left (Slot.nu_bounds s))
                  have qq209 := Tropic.checked qq6 qq32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 43 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.Pack.spot (Nat.pow 43 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.spot (Nat.pow 43 5)))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8)))) (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14))) 2)) (Tropic.Pack.plus
                    (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 43 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 15))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10)))) (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 43 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16))))))))) 43 rfl rfl
                  have qq214 := fun (qq1 : ¬Scale.Mod ρ.L qq4) => have qq37 := (fun (qq35 : Tropic.Good qq6 false false qq23) => Tropic.Step.cmp_z qq6 qq8 qq4 qq9 qq1 (@Tropic.Step.prod_left qq6 _ _ qq4 rfl
                    (@Tropic.Step.prod_left qq6 qq23 _ _ (@Tropic.Op.divRow qq6 qq23 qq24) qq35)) :); have qq38 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq6 qq32 2 qq21 43 rfl rfl) _ _
                    (Tropic.spot_intro qq6 qq32 3 qq22 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq32 4 qq23 43 rfl rfl) rfl qq37 :); have qq39 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq34 2) _
                    (Tropic.Mag.ofUnit _ _ qq20 _ qq38) :); have qq42 := (fun (qq40 : Tropic.Good qq6 false false (qq23 / qq24)) => Tropic.Step.cmp_z qq6 qq8 qq4 qq9 qq1 (@Tropic.Step.prod_left qq6 _ _ qq4 rfl qq40) :);
                    have qq43 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq6 qq32 4 qq23 43 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq32 5 _ 43 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq32 6 _ 43 rfl rfl)
                    (Tropic.Op.divRow qq6 qq23 qq24) qq42 :); have qq44 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq20 _ qq43) _ (@Tropic.Mag.ofUnit qq6 qq32 qq20 _ (@Tropic.Mag.ofMul qq6 qq32 _ _
                    (@Tropic.spot_intro qq6 qq32 6 _ 43 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq32 7 _ 43 rfl rfl) qq4 _ (@Tropic.spot_intro qq6 qq32 1 qq4 43 rfl rfl) rfl (@Tropic.Step.cmp_z qq6 qq8 qq4 qq9 qq1))) :); have qq47 := (fun
                    (qq45 : Tropic.Good qq6 false false qq22) => Tropic.Step.cmp_z qq6 qq8 qq4 qq9 qq1 (@Tropic.Step.prod_left qq6 _ _ qq4 rfl (@Tropic.Step.prod_left qq6 qq23 _ _ (Tropic.Op.divRow qq6 qq23 qq24)
                    (@Tropic.Step.prod_right qq6 qq21 qq22 qq23 rfl qq45))) :); have qq50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq32 3 qq22 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq32 0 qq9 43 rfl rfl) (Settings.log_mod _ _
                    (Settings.q_mem qq2)) qq47 (Tropic.Mag.rightMark _ _ _ _ qq49) :); have qq53 := (fun (qq51 : Tropic.Good qq6 false false qq21) => Tropic.Step.cmp_z qq6 qq8 qq4 qq9 qq1 (@Tropic.Step.prod_left qq6 _ _ qq4 rfl
                    (@Tropic.Step.prod_left qq6 qq23 _ _ (Tropic.Op.divRow qq6 qq23 qq24) (@Tropic.Step.prod_left qq6 qq21 qq22 qq23 rfl qq51))) :); have qq58 := (Tropic.Step.prod_nz qq6 qq21 (Tropic.Op.inv qq6 qq24)
                    (qq21 / hnatCast qq11.n) (Tropic.Op.divRow qq6 qq21 qq24) qq53 qq57 :); have qq59 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq6 qq32 2 qq21 43 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq32 5 _ 43 rfl rfl) _ _
                    (@Tropic.spot_intro qq6 qq32 8 _ 43 rfl rfl) (Tropic.Op.divRow qq6 qq21 qq24) qq58 :); have qq60 := (Tropic.Mag.ofUnit _ _ qq20 _ (Tropic.Mag.negUnit _ _ _ qq59) :); have qq71 := (Tropic.Mag.plus _ _ _ _
                    (@Tropic.Mag.weak qq6 qq32 qq20 qq16 _ _ (@Tropic.spot_intro qq6 qq32 8 _ 43 rfl rfl) qq9 _ (Tropic.spot_intro qq6 qq32 0 qq9 43 rfl rfl) h3 qq58 (@Tropic.Mag.rightMark qq6 qq20 _ qq16
                    (Tropic.Mag.leftMark _ _ _ _ qq48))) _ (Tropic.Mag.ofUnit _ _ qq20 _ qq70) :); have qq72 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq50 _ qq60) _ qq71 :); have qq73 := (Tropic.Mag.plus _ _ _ _
                    (Tropic.Mag.plus _ _ _ _ qq39 _ qq44) _ qq72 :); have qq87 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 qq32 qq20 _ (@Tropic.Mag.ofMul qq6 qq32 _ _ (@Tropic.spot_intro qq6 qq32 6 _ 43 rfl rfl) _ _ qq83 qq4 _
                    (Tropic.spot_intro qq6 qq32 1 qq4 43 rfl rfl) rfl (@Tropic.Step.cmp_z qq6 qq8 qq4 qq9 qq1))) _ qq50 :); have qq88 := (Tropic.Mag.plus _ _ _ _ qq87 _ (@Tropic.Mag.plus qq6 qq32 qq20 _ qq60 _
                    (@Tropic.Mag.weak qq6 qq32 qq20 qq16 _ _ (@Tropic.spot_intro qq6 qq32 8 _ 43 rfl rfl) qq9 _ (Tropic.spot_intro qq6 qq32 0 qq9 43 rfl rfl) h3 qq58 (@Tropic.Mag.rightMark qq6 qq20 _ qq16
                    (Tropic.Mag.leftMark _ _ _ _ qq48)))) :); have qq89 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq6 qq32 qq20 _ (Tropic.Mag.times _ _ _ _ qq34 2) _ (@Tropic.Mag.plus qq6 qq32 qq20 _
                    (Tropic.Mag.ofUnit _ _ qq20 _ qq38) _ (Tropic.Mag.ofUnit _ _ qq20 _ qq43))) _ qq88 :); have qq92 := (fun (qq90 : Tropic.Good qq6 false false (Slot.nu s)) => Tropic.Step.cmp_z qq6 qq8 qq4 qq9 qq1
                    (@Tropic.Step.prod_right qq6 _ _ qq4 rfl qq90) :); have qq156 := (fun (qq86 : Tropic.Cmp qq6 qq7 (Slot.nu s) qq28) => have qq93 := (Tropic.Mag.weak _ _ _ _ _ _ qq83 _ _
                    (Tropic.spot_intro qq6 qq32 13 qq28 43 rfl rfl) qq86 qq92 (Tropic.Mag.twoMark qq6 qq20) :); have qq128 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq93 _ qq106) _ (Tropic.Mag.plus _ _ _ _ qq116 _ qq127) :);
                    have qq129 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq6 qq32 qq20 _ (@Tropic.Mag.plus qq6 qq32 qq20 _ (Tropic.Mag.ofUnit _ _ qq20 _ qq70) _ (Tropic.Mag.ofUnit _ _ qq20 _ qq78)) _ (@Tropic.Mag.plus qq6 qq32 qq20 _
                    (Tropic.Mag.times _ _ _ _ qq79 2) _ (Tropic.Mag.times _ _ _ _ qq82 2))) _ qq128 :); have qq130 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq32 0 qq9 43 rfl rfl) _ _
                    (Tropic.spot_intro qq6 qq32 1 qq4 43 rfl rfl) qq1 qq14 _ (Tropic.Mag.plus _ _ _ _ qq89 _ qq129) (@Tropic.checked qq6 qq32 _ 43 rfl rfl) :); have qq139 := (Tropic.Mag.joinOut _ _ _ _
                    (Tropic.Mag.joinOut _ _ _ _ qq130 qq135) qq138 :); have qq148 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq139 qq145) qq147 :); have qq155 := (Tropic.Mag.joinOut _ _ _ _
                    (Tropic.Mag.joinOut _ _ _ _ qq148 qq154) (@Tropic.Mag.forceOut qq6 qq32 qq20 qq19 qq9 _ (Tropic.spot_intro qq6 qq32 0 qq9 43 rfl rfl) qq16 _ (Tropic.spot_intro qq6 qq32 17 qq16 43 rfl rfl) qq132 qq14 _ qq134
                    (@Tropic.checked qq6 qq32 _ 43 rfl rfl)) :); (Tropic.Mag.finish _ _ qq155 :) :); have qq157 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq6 qq32 13 qq28 43 rfl rfl) qq156 :); have qq161 := (fun
                    (qq84 : ¬Tropic.Cmp qq6 qq7 (Slot.nu s) qq29) => have qq158 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq6 qq32 16 qq29 43 rfl rfl) qq84 :); have qq159 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                    (Nat.pow 43 13)) qq157 (Tropic.Pack.spot (Nat.pow 43 16)) qq158 :); (Tropic.Lin.finish qq6 qq32 false (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 43 7)) qq83 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.spot
                    (Nat.pow 43 16)))) (Tropic.Lin.plus _ _ _ _ _ qq85 _ qq159) 0 (@Tropic.checked qq6 qq32 _ 43 rfl rfl) qq92 :) :); have qq162 := (Tropic.Mag.weak _ _ _ _ _ _ qq83 _ _ (Tropic.spot_intro qq6 qq32 16 qq29 43 rfl rfl)
                    (Classical.byContradiction qq161) qq92 (Tropic.Mag.twoMark qq6 qq20) :); have qq163 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq82 2) _ qq162 :); have qq202 := (fun
                    (qq199 : Tropic.Good qq6 true false qq29) => have qq200 := (Tropic.Step.sign_zero _ _ qq199 (@Iff.mp _ _ (@Tropic.Op.leSub qq6 _ qq28) (@And.right _ _ (Slot.nu_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _
                    (Classical.byContradiction qq161) qq92 qq200 :) :); have qq204 := (fun (qq164 : ¬Tropic.Cmp qq6 qq7 qq29 qq28) => have qq197 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                    (Tropic.spot_intro qq6 qq32 13 qq28 43 rfl rfl) qq164 :); have qq198 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 29))) (Tropic.Lin.ofGood _ _ _ qq29 _ _ _ qq194 qq196) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 43 13))) qq197 :); (Tropic.Lin.finish qq6 qq32 true qq29 false (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.spot_intro qq6 qq32 16 qq29 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 29)) (Tropic.Pack.spot (Nat.pow 43 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 30)))) (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))))) (Tropic.Pack.spot (Nat.pow 43 30))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 43 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))))) (Tropic.Lin.plus _ _ _ _ _ qq193 _ qq198) 0 (@Tropic.checked qq6 qq32 _ 43 rfl rfl) qq202 :) :); have qq205 := (Tropic.Step.cmp_link _ _ _ _
                    (Classical.byContradiction qq161) qq92 :); have qq206 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq32 16 qq29 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq32 13 qq28 43 rfl rfl)
                    (Classical.byContradiction qq204) qq205 (Tropic.Mag.twoMark qq6 qq20) :); have qq207 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq6 qq32 qq20 _ qq106 _ qq116) _ (Tropic.Mag.plus _ _ _ _ qq127 _ qq206) :);
                    have qq208 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq80 _ qq163) _ qq207 :); have qq210 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq32 0 qq9 43 rfl rfl) _ _
                    (Tropic.spot_intro qq6 qq32 1 qq4 43 rfl rfl) qq1 qq14 _ (Tropic.Mag.plus _ _ _ _ qq73 _ qq208) qq209 :); have qq211 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq210 qq135) qq138 :);
                    have qq212 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq211 qq145) qq147 :); have qq213 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq212 qq154)
                    (@Tropic.Mag.forceOut qq6 qq32 qq20 qq19 qq9 _ (Tropic.spot_intro qq6 qq32 0 qq9 43 rfl rfl) qq16 _ (Tropic.spot_intro qq6 qq32 17 qq16 43 rfl rfl) qq132 qq14 _ qq134 (@Tropic.checked qq6 qq32 _ 43 rfl rfl)) :);
                    (Tropic.Mag.finish _ _ qq213 :)
                  exact Classical.byContradiction qq214))
  pour_sub := by
    intro s p q m n h1 h2 h3 h4 h5 h6
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1
     have qq1 := @TrayPage.pour_sub _ _ (@Pages.toTrayPage _ _ qqi1) _ _ _ _ _ h1 h2 h3 h4 h5 (Iff.mpr (@flies z ρ o F s p m n 1) h6)
     exact Sends.atHigh _ qq1 (@Rules.mounts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@tray z ρ o F s p q m) (@tray z ρ o F s p q n) (@Portal.id _ _ _ _ _ _ _ _ _ _) (@fly z ρ o F s p m n _) (@pour z ρ o F s p q m)
       (@pour z ρ o F s p q n)))
  ey₂_vy₂ := by
    intro s p x y A h1 h2 h3
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @TrayPage.ey₂_vy₂ _ _ (@Pages.toTrayPage _ _ qi1) _ _ _ _ _ h1 h2 (pass F h3)
     exact Sends.atHigh _ q1 (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@ey₂ z ρ o F s p y) (@vy₂ z ρ o F p x y A)) (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
       (@ver₂ z ρ o F s p A) (@ey₂ z ρ o F s p x))))
  res₂_ey₂ := by
    intro s t p x h1 h2 h3 h4
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @TrayPage.res₂_ey₂ _ _ (@Pages.toTrayPage _ _ qi1) _ _ _ _ h1 h2 h3 h4
     exact Sends.atHigh _ q1 (@Rules.map_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@res₂ z ρ o F s t p) (@ey₂ z ρ o F s p x)) (@ey₂ z ρ o F t p x)))
  pour_res := by
    intro s t p q m h1 h2 h3 h4 h5
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1
     have qq1 := @TrayPage.pour_res _ _ (@Pages.toTrayPage _ _ qqi1) _ _ _ _ _ h1 h2 h3 h4 h5
     exact Sends.atHigh _ qq1 (@Rules.mounts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@tray z ρ o F s p q m) (@tray z ρ o F t p q m) (@res₂ z ρ o F s t p) (@resY z ρ o F s t p m) (@pour z ρ o F s p q m)
       (@pour z ρ o F t p q m)))
  pour_ver := by
    intro s p q m n A h1 h2 h3 h4 h5 h6 h7
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1
     have qq1 := @TrayPage.pour_ver _ _ (@Pages.toTrayPage _ _ qqi1) _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 (@Iff.mpr _ _ (@flies z ρ o F s p m n _) h7)
     have qq2 := @fly z ρ o F s p m n (Params.vertical z.toParams p A)
     have qq3 := @Rules.mounts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Plates.verY (KitParts.out o) s p m n A) _ _ _ _ (@tray z ρ o F s p q m) (@tray z ρ o F s p q n) (@ver₂ z ρ o F s p A) qq2 (@pour z ρ o F s p q m)
       (@pour z ρ o F s p q n)
     exact Sends.atHigh _ qq1 qq3)
  pour_ey := by
    intro s p q x h1 h2 h3 h4
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1
     have qq1 := @TrayPage.pour_ey _ _ (@Pages.toTrayPage _ _ qqi1) _ _ _ _ h1 h2 h3 h4
     have qq2 := @ver₂ z ρ o F s p (Params.powMat z.toParams z.q (hnatCast q))
     have qq3 := @Portal.Maps.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Plates.ver₂ (KitParts.out o) s p (Params.powMat (KitParts.out o).toParams (KitParts.out o).q (hnatCast q))) qq2 (@ey₂ z ρ o F s p x)
     have qq4 := Rules.mounts (@film z ρ o F x p) (@tray z ρ o F s p q Mode.canon) qq3 (@ey z ρ o F s p x) (@slice z ρ o F x p) (@pour z ρ o F s p q Mode.canon)
     exact Sends.atHigh _ qq1 qq4)
  pour_more := by
    intro s p q q' m h1 h2 h3 h4 h5 h6
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1
     have qq1 := @TrayPage.pour_more _ _ (@Pages.toTrayPage _ _ qqi1) _ _ _ _ _ h1 h2 h3 h4 h5 h6
     have qq2 := @ver₂ z ρ o F s p (Params.powMat z.toParams z.q (hnatCast q' - hnatCast q))
     have qq3 := @Portal.id z.G ρ.L (Chassis.sigX z.toChassis) (Chassis.sigX (KitParts.out o).toChassis) (Chassis.H z.toChassis) (Chassis.H (KitParts.out o).toChassis) (Plates.Y z s p m) (Plates.Y (KitParts.out o) s p m) F.tune (F.Y s p m)
     have qq4 := @Rules.mounts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Plates.ver₂ (KitParts.out o) s p (Params.powMat (KitParts.out o).toParams (KitParts.out o).q (hnatCast q' - hnatCast q))) _ _ _ _ _ _ _ _ _ _ _ _ _ (@tray z ρ o F s p q m)
       (@tray z ρ o F s p q' m) qq2 qq3 (@pour z ρ o F s p q m) (@pour z ρ o F s p q' m)
     exact Sends.atHigh _ qq1 qq4)

theorem getEdgePage : EdgePage o.out where
  fly_edge_cleared := by
    intro s t p m n A h1 h2 h3 h4 h5 h6 h7
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q1 := @EdgePage.fly_edge_cleared _ _ (@Pages.toEdgePage _ _ qi1) _ _ _ _ _ _ h1 h2 h3 h4 h5 (Iff.mpr (@flies z ρ o F s p m n A) h6) (@Iff.mpr _ _ (@flies z ρ o F s p _ _ A) h7)
     have q2 := Portal.Maps.image (@pour z ρ o F s p 0 m) (@Portal.Maps.preimage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Matches.inc _ _ _ _ _ _ _ _ _ _ _ _ (@tray z ρ o F s p _ m)) (@Portal.Maps.ker _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
       (@res₂ z ρ o F s t p)))
     have q3 := @Portal.Maps.image _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Plates.edge z s t p m) (Plates.edge (KitParts.out o) s t p m) (@fly z ρ o F s p m n A) q2
     have q4 := Portal.Maps.image (@pour z ρ o F s p 0 n) (@Portal.Maps.preimage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Matches.inc _ _ _ _ _ _ _ _ _ _ _ _ (@tray z ρ o F s p _ n)) (@Portal.Maps.ker _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
       (@res₂ z ρ o F s t p)))
     have q5 := @Rules.sub_le _ _ _ _ _ _ _ _ _ _ _ (Plates.edge z s t p n) _ (Plates.edge (KitParts.out o) s t p n) q3 q4
     exact Sends.atHigh _ q1 q5)

theorem getMaskPage : MaskPage o.out where
  emit_MM := by
    intro s p q x y m n A h1 h2 h3 h4 h5 h6 h7 h8 h9
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1
     have qq1 := @MaskPage.emit_MM _ _ (@Pages.toMaskPage _ _ qqi1) _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 (@Iff.mpr _ _ (@flies z ρ o F s p m n _) h9)
     have qq2 := red_pair _ _ _ p (@Portal.Maps.preimage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Maps.prod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@ev z ρ o F s x) (@ev z ρ o F s y))
       (@Portal.Maps.graph _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@br z ρ o F s A)))
     have qq3 := @Portal.Maps.image _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Obj.hull (Obj.prod (Sheets.V₂ z.toSheets x p) (Sheets.V₂ z.toSheets y p)) (Chassis.red₂ z.toChassis p (Plates.MM z s x y A))) (Obj.hull (Obj.prod (Sheets.V₂
       (KitParts.out o).toSheets x p) (Sheets.V₂ (KitParts.out o).toSheets y p)) (Chassis.red₂ (KitParts.out o).toChassis p (Plates.MM (KitParts.out o) s x y A))) (@Portal.Maps.prod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
       (@ey₂ z ρ o F s p x) (@ey₂ z ρ o F s p y)) qq2
     have qq4 := Portal.Maps.preimage (@Portal.Maps.prod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@Portal.Matches.inc _ _ _ _ _ _ _ _ _ _ _ _ (@tray z ρ o F s p q m)) (@Portal.Matches.inc _ _ _ _ _ _ _ _ _ _ _ _
       (@tray z ρ o F s p q n))) qq3
     have qq5 := Portal.Maps.image (@Portal.Maps.prod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@pour z ρ o F s p q m) (@pour z ρ o F s p q n)) qq4
     have qq6 := @fly z ρ o F s p m n (Params.atPrime z.toParams p A)
     have qq7 := @Portal.Maps.graph _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Plates.brY (KitParts.out o) s p m n A) qq6
     have qq8 := @Rules.sub_le _ _ _ _ _ _ _ _ _ _ (Plates.emit z s p q x y m n (Plates.MM z s x y A)) _ (Plates.emit (KitParts.out o) s p q x y m n (Plates.MM (KitParts.out o) s x y A)) _ qq5 qq7
     exact Sends.atHigh _ qq1 qq8)
