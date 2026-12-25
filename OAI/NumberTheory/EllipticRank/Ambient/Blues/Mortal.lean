-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.ExitMusic
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Echo
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Feedback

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

open Filter
variable [PrismAPI] [Spectrum.WAPI] [z.toPlayhouse.OffBook]
variable {I : NSA.Obj.{0}} [z.G.Small I] [HFinite I] {s : I → Slot}

namespace Bench
variable {z} (b : z.Bench)

set_option maxHeartbeats 4000000 in
lemma washed {u d f} (ls : Legal s)
    (spot : ∀ i, z.Spot (s i))
    (sep : ∀ i j, i ≠ j → (s i).Apart (s j))
    (reach : u ≤ hsum (fun i => (s i).mu))
    (h : b.Tight (z.n * (u-z.fold)) f)
    (w : ∀ i, b.wash d (s i) (b.dye f)) :
    b.listen d f ≤ z.strings * (1/z.n) := by
  have c := z.curtain
  have t := z.score
  have th i := (spot i).1.trans z.master_mem
  have sm : (hcard I : ℝˢ) ≤ z.fader := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
     let q4 := Tropic.Step.one q3
     have q5 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v (Playhouse.high z.toPlayhouse).r) (Scale.v (Playhouse.high z.toPlayhouse).h) q4) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
     have q6 := Tropic.Step.cmp_link q3 (Q 400000000) (Scale.v (Playhouse.high z.toPlayhouse).h) q4 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q5)
     let q8 := Tropic.Step.two q3
     let q9 := Q 510000000
     have q10 := Tropic.Op.subRow q3 (hnatCast (hcard I)) (Playhouse.fader z.toPlayhouse)
     let q11 := Tropic.Step.cost q3 (Scale.v (EjS 50))
     let q12 := Tropic.Step.cost q3 (Scale.v (G z))
     let q13 := Scale.v (Playhouse.high z.toPlayhouse).sharp
     have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q15 : (Tropic.Basis q3) := { base := 19, env := Tropic.fork q3 9 (Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q11) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.v (EjS 50)) (Tropic.fork q3 3 (fun h => q12)
                                        fun h => Scale.v (G z)))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => Ej 75) fun h => hnatCast (hcard I)) (Tropic.fork q3 7 (fun h => Ej 55) (Tropic.fork q3 8 (fun h => Tropic.Step.cost q3 (Ej 55))
                                        fun h => q13)))) (Tropic.fork q3 14 (Tropic.fork q3 11 (Tropic.fork q3 10 (fun h => Tropic.Op.sub q3 q13 (Scale.v (EjS 50))) fun h => q9) (Tropic.fork q3 12 (fun h => Tropic.Op.sub q3 (hnatCast
       (hcard I)) (Playhouse.fader z.toPlayhouse)) (Tropic.fork q3 13 (fun h => Playhouse.fader z.toPlayhouse) fun h => Tropic.Op.sub q3 (Playhouse.fader z.toPlayhouse) (Ej 75)))) (Tropic.fork q3 16 (Tropic.fork q3 15 (fun h =>
       Tropic.Op.sub q3 (Ej 0) (Ej 75)) fun h => Ej 0) (Tropic.fork q3 17 (fun h => Tropic.Op.sub q3 (Ej 0) q9) (Tropic.fork q3 18 (fun h => 2) fun h => Tropic.Op.sub q3 2 (Scale.v (G z)))))) }
     have q16 := Tropic.spot_intro q3 q15 12 (Tropic.Op.sub q3 (hnatCast (hcard I)) (Playhouse.fader z.toPlayhouse)) 19 rfl rfl
     have q17 := Tropic.spot_intro q3 q15 13 (Playhouse.fader z.toPlayhouse) 19 rfl rfl
     have q18 := Tropic.spot_intro q3 q15 6 (hnatCast (hcard I)) 19 rfl rfl
     have q19 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q18 q10)
     have q20 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 q15 _ _ (@Tropic.spot_intro q3 q15 14 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q3 q15 5 _ 19 rfl rfl) _ _ q17 (@Tropic.Op.subRow q3 _ _))
     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q15 _ _ (@Tropic.spot_intro q3 q15 15 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q3 q15 5 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q3 q15 16 _ 19 rfl rfl) (@Tropic.Op.subRow q3 _ _)) _
       (@Tropic.Lin.rzNeg q3 q15 _ (@Tropic.Lin.radd q3 q15 _ _ (@Tropic.spot_intro q3 q15 17 _ 19 rfl rfl) q9 _ (@Tropic.spot_intro q3 q15 11 q9 19 rfl rfl) _ _ (@Tropic.spot_intro q3 q15 16 _ 19 rfl rfl) (@Tropic.Op.subRow q3 _ q9)))
     have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20) _ q21
     have q29 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ _) (@And.left _ _ (@Playhouse.weather _ qi1)))
     have q30 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q3 q15 14 _ 19 rfl rfl) q29
     have q31 := Tropic.spot_intro q3 q15 15 (Tropic.Op.sub q3 (Ej 0) (Ej 75)) 19 rfl rfl
     have q32 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Ej 0) (Ej 75))) (Tropic.Op.leSub q3 (Ej 0) (Ej 75)) (@And.left _ _ (@Ej_trigger _))
     have q33 := @Iff.mp _ (Tropic.Good q3 false false (Tropic.Op.sub q3 (Ej 0) q9)) (Tropic.Op.eqSub q3 (Ej 0) q9) (And.left (And.right (Ej_trigger 0)))
     have q34 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q3 q15 17 _ 19 rfl rfl) (Tropic.Step.of_zero _ _ false q33)
     have q35 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q31 q32) (Tropic.Pack.spot (Nat.pow 19 17)) q34
     have q36 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 14)) q30 _ q35
     have q39 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 510000000 rfl
     have q40 := @Iff.mp _ (¬Tropic.Cmp q3 (Q 400000000) q9 q4) (@Iff.refl _) (Q_gap q39)
     have q42 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q15 1 q4 19 rfl rfl)
     have q43 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q3 (Ej 55) (Ej 50)) _ (Tropic.Mag.negUnit _ _ _ q42)
     have q44 := Tropic.spot_intro q3 q15 4 (Scale.v (G z)) 19 rfl rfl
     have q46 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q42)
     have q49 := fun (q47 : Tropic.Good q3 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q47)
     have q54 := @Iff.mp _ (¬Tropic.Cmp q3 q8 q9 q4) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q55 := Tropic.checked q3 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))) 19 rfl rfl
     have q58 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (Ej 55) (Ej 50))
     have q61 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q3 q15 _ (@Tropic.Lin.rscale q3 q15 _ _ (@Tropic.spot_intro q3 q15 18 _ 19 rfl rfl) q4 _ (Tropic.spot_intro q3 q15 1 q4 19 rfl rfl) 1 2 (@Tropic.Op.castRow q3 2)) _
       (@Tropic.Lin.radd q3 q15 _ _ (@Tropic.spot_intro q3 q15 19 _ 19 rfl rfl) _ _ q44 _ _ (@Tropic.spot_intro q3 q15 18 _ 19 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
     have q62 := Tropic.spot_intro q3 q15 19 (Tropic.Op.sub q3 2 (Scale.v (G z))) 19 rfl rfl
     have q63 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (Scale.v (G z)))) (Tropic.Op.leSub q3 2 (Scale.v (G z))) (Scale.two_le (View.level z.v))
     have q66 := fun (q60 : ¬Tropic.Promo q3 true q4 (Scale.v (G z))) => have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q44 q60) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 19 19))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q62 q63) :); (Tropic.Lin.finish q3 q15 true q4 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q3 q15 1 q4 19 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                             (Nat.pow 19 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 19)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 19 18))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 19 19))))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q64) 1 (@Tropic.checked q3 q15 _ 19 rfl rfl) (Tropic.Step.pos_one q3) :)
     have q67 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q66)
     have q68 := Tropic.spot_intro q3 q15 2 (Scale.v (EjS 50)) 19 rfl rfl
     have q72 := fun (q70 : Tropic.Good q3 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q70)
     have q78 := Tropic.Lin.ofGood _ _ false q13 true _ _ (@Tropic.spot_intro q3 q15 10 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q13 _) rfl)
     have q81 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v (Playhouse.high z.toPlayhouse).h) q13 q4) (@Iff.refl _) (@And.left _ _ (@Settings.on_h _))
     have q83 := fun (q77 : ¬Tropic.Cmp q3 q8 q13 (Scale.v (EjS 50))) => have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q68 q77) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 19 10))) q78 :); have q80 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q15 _ q13 _ (@Tropic.Lin.radd q3 q15 _ _ (@Tropic.spot_intro q3 q15 10 _ 19 rfl rfl) _ _ q68 q13 _
       (Tropic.spot_intro q3 q15 9 q13 19 rfl rfl) (@Tropic.Op.subRow q3 q13 _))) _ q79 :); (Tropic.Lin.finish q3 q15 false q13 true (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q3 q15 9 q13 19 rfl rfl) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                               (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                               (Nat.pow 19 10))))) q80 0 (@Tropic.checked q3 q15 _ 19 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q81) :)
     have q84 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q83) (Tropic.Step.cmp_z _ _ _ _ q81)
     have q85 := Tropic.Mag.weak _ _ _ q8 _ _ q68 _ _ (Tropic.spot_intro q3 q15 0 q11 19 rfl rfl) (Tropic.Step.cost_lb q3 (Scale.v (EjS 50))) q84 (Tropic.Mag.rootMark q3 q8)
     have q86 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q15 9 q13 19 rfl rfl) _ _ q68 (Classical.byContradiction q83) (Tropic.Step.cmp_z _ _ _ _ q81) (Tropic.Mag.rootMark q3 q8)
     have q88 := Iff.refl (¬Grow 2 (Scale.v (Playhouse.high z.toPlayhouse).G) 1)
     have q89 := Settings.on_G ((Playhouse.high z.toPlayhouse).toSettings)
     have q90 := @Iff.mp _ (¬Tropic.Cmp q3 q8 q13 q4) q88 (And.left q89)
     have q91 := Tropic.checked q3 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))))) 19 rfl rfl
     have q93 := fun (q69 : Tropic.Cmp q3 q8 q11 q4) => have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q15 0 q11 19 rfl rfl) _ _ (Tropic.spot_intro q3 q15 1 q4 19 rfl rfl) q69 q72 (Tropic.Mag.rootMark q3 q8) :);
       have q74 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q15 0 q11 19 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q46 _ q73) (@Tropic.checked q3 q15 _ 19 rfl rfl) :); have q75 := (Tropic.Mag.marked _ _ _ _ _
       (Tropic.spot_intro q3 q15 0 q11 19 rfl rfl) q74 :); have q76 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q8 _ q42) _ q75 :); have q87 := (Tropic.Mag.plus _ _ _ _ q76 _ (Tropic.Mag.plus _ _ _ _ q85 _ q86) :);
       have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q15 1 q4 19 rfl rfl) _ _ (Tropic.spot_intro q3 q15 9 q13 19 rfl rfl) q90 q6 _ q87 q91 :); (Tropic.Mag.finish _ _ q92 :)
     have q94 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q3 q15 0 q11 19 rfl rfl) _ _ q68 (Tropic.Step.cost_ub _ _ q93) q72 q58
     have q95 := Tropic.Mag.plus _ _ _ _ q94 _ (@Tropic.Mag.weak q3 q15 _ _ _ _ q68 q4 _ (Tropic.spot_intro q3 q15 1 q4 19 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q84 (@Tropic.Mag.rightMark q3 _ _ _ (@Tropic.Mag.rootMark q3 _)))
     have q96 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q15 0 q11 19 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q43 _ q95) (@Tropic.checked q3 q15 _ 19 rfl rfl)
     have q97 := Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ (Tropic.spot_intro q3 q15 1 q4 19 rfl rfl) (And.right (View.range z.v)) (Tropic.Step.cmp_link _ q8 _ _ q67 q6) q96
     have q103 := Tropic.Lin.ofGood _ _ _ (Ej 75) _ _ _ (@Tropic.spot_intro q3 q15 14 _ 19 rfl rfl) q29
     have q108 := fun (q106 : ¬Tropic.Promo q3 true q9 (Ej 75)) => Tropic.Lin.finish q3 q15 true q9 true (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.spot_intro q3 q15 11 q9 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 19 17)) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19 15))) (Tropic.Pack.spot (Nat.pow 19 17)))) (@Tropic.Lin.plus q3 q15 _ q9 _ (@Tropic.Lin.plus q3 q15 _ q9 _ (@Tropic.Lin.ofZero q3 q15 _ q9 _ q21) _ (@Tropic.Lin.ofNotPromo q3 q15 q9 _ _ _ (Tropic.spot_intro q3 q15 5
       (Ej 75) 19 rfl rfl) q106)) _ q35) 0 (@Tropic.checked q3 q15 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ q9) (@And.left _ _ (@Q_large _)))
     have q109 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q108)
     have q112 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 55) 75 rfl)
     have q113 := @Iff.mp _ (¬Tropic.Cmp q3 (Ej 55) (Ej 75) q4) (@Iff.refl _) q112
     have q115 := Tropic.checked q3 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))) 19 rfl rfl
     have q117 := Tropic.spot_intro q3 q15 8 (Tropic.Step.cost q3 (Ej 55)) 19 rfl rfl
     have q118 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 50) 55 rfl)
     have q119 := @Iff.mp _ (¬Tropic.Cmp q3 (Ej 50) (Ej 55) q4) (@Iff.refl _) q118
     have q120 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q3 q15 7 (Ej 55) 19 rfl rfl) _ _ q117 (Tropic.Step.cost_lb q3 (Ej 55)) (Tropic.Step.cmp_z _ _ _ _ q119) q58
     have q121 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 q15 _ _ _ (@Tropic.spot_intro q3 q15 8 _ 19 rfl rfl) (@Tropic.Mag.leftMark q3 _ _ _ (@Tropic.Mag.rootMark q3 _))) _ q120
     have q122 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q15 _ _ q42) _ q121
     have q123 := Tropic.checked q3 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))))) 19 rfl rfl
     have q124 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q15 1 q4 19 rfl rfl) _ _ (Tropic.spot_intro q3 q15 7 (Ej 55) 19 rfl rfl) q119 q6 _ q122 q123
     have q126 := fun (q1 : ¬hnatCast (hcard I) ≤ Playhouse.fader z.toPlayhouse) => have q25 := (fun (q23 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (hnatCast (hcard I)) (Playhouse.fader z.toPlayhouse))) => q1 (@Iff.mpr _ _
       (@Tropic.Op.leSub q3 _ _) (@Tropic.Step.sign_cover q3 _ q23)) :); have q26 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q16 (Classical.byContradiction q25) :); have q38 := (fun (q7 : ¬Tropic.Cmp q3 q8 q9 (hnatCast (hcard I))) =>
       have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q18 q7) (Tropic.Pack.spot (Nat.pow 19 12)) q26 :); have q28 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q9 _ q22) _ q27 :); (Tropic.Lin.finish q3 q15 true q9 true (Tropic.Pack.spot (Nat.pow 19 11)) (@Tropic.spot_intro q3 _ 11 q9 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15))
       (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 19 16))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.spot (Nat.pow 19 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Pack.spot (Nat.pow 19 17))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q36) 0 (@Tropic.checked q3 q15 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ q9) (@And.left _ _
       (@Q_large _))) :) :); have q41 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q40) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q15 11 q9 19 rfl rfl) _ _ q18
       (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q40) (Tropic.Mag.rootMark q3 q8) :); have q57 := (fun (q45 : Tropic.Cmp q3 q8 q12 q4) => have q50 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q3 q15 3 q12 19 rfl rfl) _ _ (Tropic.spot_intro q3 q15 1 q4 19 rfl rfl) q45 q49 (Tropic.Mag.rootMark q3 q8) :); have q51 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q15 3 q12 19 rfl rfl) _
       (Tropic.Mag.plus _ _ _ _ q46 _ q50) (@Tropic.checked q3 q15 _ 19 rfl rfl) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q3 q15 1 q4 19 rfl rfl) (@Scale.Small.mod _ _ qi2) q41 q51 :);
       have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q15 1 q4 19 rfl rfl) _ _ (Tropic.spot_intro q3 q15 11 q9 19 rfl rfl) q54 q6 _ (Tropic.Mag.plus _ _ _ _ q52 _ q53) q55 :); (Tropic.Mag.finish _ _ q56 :) :);
       have q59 := (Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q3 q15 3 q12 19 rfl rfl) _ _ q44 (Tropic.Step.cost_ub _ _ q57) q49 q58 :); have q98 := (Tropic.Mag.plus _ _ _ _ q43 _ (Tropic.Mag.plus _ _ _ _ q59 _ q97) :);
       have q99 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q15 3 q12 19 rfl rfl) _ q98 (@Tropic.checked q3 q15 _ 19 rfl rfl) :); have q100 := (Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q3 q15 1 q4 19 rfl rfl)
       (@Scale.Small.mod _ _ qi2) q41 q99 :); have q102 := (Tropic.Lin.ofGood _ _ _ (Ej 75) _ _ _ q16 (Classical.byContradiction q25) :); have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 12)) q102 (Tropic.Pack.spot
       (Nat.pow 19 14)) q103 :); have q111 := (fun (q101 : ¬Tropic.Cmp q3 q8 (Ej 75) (hnatCast (hcard I))) => have q105 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q15 _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q18 q101) :); (Tropic.Lin.finish q3 q15 true (Ej 75) true (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro q3 q15 5 (Ej 75) 19 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 14)))) (Tropic.Lin.plus _ _ _ _ _ q105 _ q104) 0 (@Tropic.checked q3 q15 _ 19 rfl rfl) q109 :) :); have q114 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q3 q15 5 (Ej 75) 19 rfl rfl) _ _ q18 (Classical.byContradiction q111) (Tropic.Step.cmp_z _ _ _ _ q113) q58 :); have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q15 1 q4 19 rfl rfl) _ _
       (Tropic.spot_intro q3 q15 5 (Ej 75) 19 rfl rfl) q113 q6 _ (Tropic.Mag.plus _ _ _ _ q100 _ q114) q115 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q116 q124) :)
     exact Classical.byContradiction q126)
  obtain ⟨s,rfl⟩ := ls.internal
  (suffices q0 : ∀ (P : Production), ∀ (S : Shape (Production.frame P).g), ∀ (F : Production.Panel P S), ∀ (capture : Shape (Production.frame P).g), ∀ (x : Bundle
     (Production.frame P).C capture), ∀ {x35 : Type}, ∀ (x36 : x35 → Stamp), (∀ (i j : x35), ¬i = j → (x36 i).b ≤ (x36 j).a ∨ (x36 j).b ≤ (x36 i).a) → ∀ {x38 : ℝ}, ∀ [x39 : Finite x35], (@LE.le ℝ _ x38 (@FMeasure.eval x35
     (@FMeasure.count x35 (@Finset.univ x35 (@Fintype.ofFinite x35 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x35⟩, x39⟩)))) (fun i => (x36 i).t * Band.ell
     (x36 i).toBand))) → ∀ {x41 : Production.Row P x}, ∀ {x42 : Shape.Hom capture S}, (∀ (i : x35), @Membership.mem (@StdWire.G (@StdWire.mk (Production.Panel.Swab x F) (@Pi.addCommGroup F.T (fun a =>
     (Production.floor P x).Ω → Scenery.Chord P.toScenery (Production.shard P)) (fun (x44 : F.T) => @Pi.addCommGroup ((Production.floor P x).Ω) (fun a => Scenery.Chord P.toScenery (Production.shard P)) (fun
     (x45 : (Production.floor P x).Ω) => @Pi.addCommGroup (Scenery.Seat P.toScenery (Production.shard P)) (fun (x46 : Scenery.Seat P.toScenery (Production.shard P)) => @Frost.SpectrumWire P.K P.L _ (Swab._proof_1
     ⟨⟨⟨⟨⟨PUnit.unit, P⟩, capture⟩, x⟩, S⟩, F⟩)) _))))) (@AddSubgroup (@StdWire.G (@StdWire.mk (Production.Panel.Swab x F) (@Pi.addCommGroup F.T (fun a => (Production.floor P x).Ω → Scenery.Chord P.toScenery (Production.shard P)) (fun
     (x44 : F.T) => @Pi.addCommGroup ((Production.floor P x).Ω) (fun a => Scenery.Chord P.toScenery (Production.shard P)) (fun (x45 : (Production.floor P x).Ω) => @Pi.addCommGroup (Scenery.Seat P.toScenery (Production.shard P)) (fun
     (x46 : Scenery.Seat P.toScenery (Production.shard P)) => @Frost.SpectrumWire P.K P.L _ (Swab._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, P⟩, capture⟩, x⟩, S⟩, F⟩)) _))))) (@AddCommGroup.toAddGroup (@StdWire.G (@StdWire.mk (Production.Panel.Swab x F)
     (@Pi.addCommGroup F.T (fun a => (Production.floor P x).Ω → Scenery.Chord P.toScenery (Production.shard P)) (fun (x44 : F.T) => @Pi.addCommGroup ((Production.floor P x).Ω) (fun a => Scenery.Chord P.toScenery (Production.shard P)) (fun
     (x45 : (Production.floor P x).Ω) => @Pi.addCommGroup (Scenery.Seat P.toScenery (Production.shard P)) (fun (x46 : Scenery.Seat P.toScenery (Production.shard P)) => @Frost.SpectrumWire P.K P.L _ (Swab._proof_1
     ⟨⟨⟨⟨⟨PUnit.unit, P⟩, capture⟩, x⟩, S⟩, F⟩)) _))))) (@StdWire.group (@StdWire.mk (Production.Panel.Swab x F) (@Pi.addCommGroup F.T (fun a => (Production.floor P x).Ω → Scenery.Chord P.toScenery (Production.shard P)) (fun (x44 : F.T) =>
     @Pi.addCommGroup ((Production.floor P x).Ω) (fun a => Scenery.Chord P.toScenery (Production.shard P)) (fun (x45 : (Production.floor P x).Ω) => @Pi.addCommGroup (Scenery.Seat P.toScenery (Production.shard P)) (fun
     (x46 : Scenery.Seat P.toScenery (Production.shard P)) => @Frost.SpectrumWire P.K P.L _ (Swab._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, P⟩, capture⟩, x⟩, S⟩, F⟩)) _))))))) _ (Production.Panel.wash F x41 (x36 i))
     (Production.Panel.dye x F x42)) → (Production.Panel.Tight F x (Nat.cast P.dial.n * (x38 - Scenery.fold P.toScenery)) x42) → (Scenery.Curtained P.toScenery) → (Score (Theater.P
     (Scenery.theater P.toScenery)) P.K0) → (∀ (i : x35), @LE.le ℝ Real.instPreorder.toLE ((x36 i).t) (Nat.cast (Scenery.N P.toScenery))) → (@LE.le ℝ _ (Nat.cast (Nat.card x35)) (Nat.cast
     (Scenery.N P.toScenery))) → Production.tOh P x x41 x42 ≤ Nat.cast (Nat.card F.T) * (1 / Nat.cast P.dial.n) from (by
      rename_i qi1 _ _ _ qi2
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Production
      let q5 := z.toPlayhouse
      let q6 := q5.p
      let q15 := Input.shapes (Playhouse.input q5 z.v)
      let q24 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
        (Production.frame ρ.2).g) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v z.r).val)
      have q25 := thePanel._proof_3 q5 z.v
      have q26 := piPresent q5 z.v
      have q27 := thePanel._proof_6 q5 z.v
      let q36 := Input.shapes (feed z)
      let q50 := fixed Stamp
      let q56 := Arr I q50
      let q77 := fixed ℝ
      let q106 := HMeasure.count (HFinset.univ I)
      let q107 := opackOn (HFinset.pred (HMeasure.supp q106)) fun i => Slot.mu (ieval s i)
      have q134 := @instMulHy._proof_1 ℝ Real.instMul
      let q164 := Input.Map (feed z) b.R (String z)
      have q176 := @Swab._proof_2 z
      have q177 := @Swab._proof_5 z
      have q178 := @Swab._proof_6 z
      have q203 := @Tight._proof_1 z
      have q204 := @Tight._proof_4 z
      have q205 := @Tight._proof_5 z
      let q210 := Playhouse.n q5
      let q211 : (Hy ℝ) := hnatCast q210
      let q212 := u - Playhouse.fold q5
      have q220 := @instSubHy._proof_1 ℝ Real.instSub u (Playhouse.fold q5)
      let q291 := 1 / q211
      have q292 := @instMulHy._proof_1 ℝ Real.instMul (strings z) q291
      have q293 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (Voices z))
      have q295 := Voices._proof_1 z
      have q296 := Voices._proof_2 z
      have q297 := Voices._proof_3 z
      have q306 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 1 q211
      have q354 := fun (q1 : ShelfModel.Stage) => have q352 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q6 q2) => have q350 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), q2 (q7.run i) = q2 (q7.run i)) =>
        have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q7)) :);
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((Playhouse.input q5 z.v).f) _ (fun i => Production.frame (q2 (q7.run i))) (@Transfer.Prog.models_empty q7.stage) q9 :);
        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q10 :); have q349 := (fun (q12 : Reidx q7.stage) (q13 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q7.run (q12.run i)))).g) (q14 : Rep q12.stage
        (String z).val q13) => have q347 := (fun (q16 : Reidx q12.stage) (q17 : ∀ (i : ShelfModel.Sample), q13 (q16.run i) = q13 (q16.run i)) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run
        (q12.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _
        ((Playhouse.wire q5 z.v z.r).val) _ (fun i => q13 (q16.run i)) q18 (@Rep.reidx _ q15 _ _ q13 q14 q16) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Panel ρ.1.2 ρ.2) _ _ q19 :); have q346 := (fun
        (q21 : Reidx q16.stage) (q22 : (i : ShelfModel.Sample) → Production.Panel (q2 (q7.run (q12.run (q16.run (q21.run i))))) (q13 (q16.run (q21.run i)))) (q23 : @Rep (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q16) q21) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v z.r)))) (fun (i : ShelfModel.Sample) => Production.Panel (q2 (@Reidx.run q1 q7 (@Reidx.run
        (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q16 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q16) q21 i))))) (q13 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q16
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q16) q21 i)))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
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
        have q344 := (fun (q28 : Reidx q21.stage) (q29 : ∀ (i : ShelfModel.Sample), q22 (q28.run i) = q22 (q28.run i)) => have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) q21) q28)) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q7.run (q12.run (q16.run (q21.run (q28.run i))))))) (@Transfer.Prog.models_empty q28.stage) q30 :);
        have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q31 :); have q343 := (fun (q33 : Reidx q28.stage) (q34 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q7.run (q12.run (q16.run (q21.run (q28.run
        (q33.run i)))))))).g) (q35 : Rep q33.stage b.R.val q34) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ ((Playhouse.showing q5 z.v).p) _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run
        (q33.run i))))))) (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) q21) q28) q33) :);
        have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2
        (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run i)))))))) (@Transfer.Prog.models_empty q33.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q36 _ b.R.val _ q34 q39 q35 :);
        have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q40 :); have q156 := (Rep.reidx (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ q13 q14 q16) q21) q28) q33 :); have q342 := (fun
        (q42 : Reidx q33.stage) (q43 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run i))))))))).C (q34 (q42.run i))) (q44 : Rep q42.stage b.x q43) =>
        have q143 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) q21) q28) q33) q42 :); have q340 := (fun (q45 : Reidx q42.stage)
        (q46 : ∀ (i : ShelfModel.Sample), q43 (q45.run i) = q43 (q45.run i)) => have q173 := (Rep.reidx (@Rep.reidx _ q24 _ _ _ (@Rep.reidx _ q24 _ _ _ (@Rep.reidx _ q24 _ _ q22 q23 q28) q33) q42) q45 :); have q338 := (fun
        (q47 : ShelfModel.Sample → Type) (q48 : Rep q45.stage I q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q47 (@Transfer.Prog.models_empty q45.stage) q48 :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q50 _ (fun i => Stamp) q49 (@Transfer.tr_std q45.stage Type Stamp) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q51 :);
        have q337 := (fun (q53 : Reidx q45.stage) (q54 : (i : ShelfModel.Sample) → q47 (q53.run i) → Stamp) (q55 : Rep q53.stage s q54) =>
        have q96 : (∀ (q57 : NSA.Obj.El I) (q58 : Reidx q53.stage) (q59 : (i : ShelfModel.Sample) → q47 (q53.run (q58.run i))), Rep q58.stage q57 q59 → Transfer.Tr q58.stage (∀ (x : NSA.Obj.El I), q57 ≠ x → Slot.Apart (ieval s q57)
          (ieval s x)) fun i => ∀ (y : q47 (q53.run (q58.run i))), ¬q59 i = y → (q54 (q58.run i) (q59 i)).b ≤ (q54 (q58.run i) y).a ∨ (q54 (q58.run i) y).b ≤ (q54 (q58.run i) (q59 i)).a) := (fun (q57 : NSA.Obj.El I) (q58 : Reidx q53.stage)
        (q59 : (i : ShelfModel.Sample) → q47 (q53.run (q58.run i))) (q60 : Rep q58.stage q57 q59) => let q66 := (Slot.I (ieval s q57) :);
        have q94 : (∀ (q61 : NSA.Obj.El I) (q62 : Reidx q58.stage) (q63 : (i : ShelfModel.Sample) → q47 (q53.run (q58.run (q62.run i)))), Rep q62.stage (α := fun (i : ShelfModel.Sample) => q47 (q53.run (q58.run
          (q62.run i)))) q61 q63 → Transfer.Tr q62.stage (¬q57 = q61 → Slot.Apart (ieval s q57) (ieval s q61)) fun (i : ShelfModel.Sample) => ¬q59 (q62.run i) = q63 i → LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst
          (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q54 (q58.run (q62.run i)) (q59 (q62.run i))).b) (q54 (q58.run (q62.run i)) (q63 i)).a)) : ℝ) (Sigma.snd
          (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q54 (q58.run (q62.run i)) (q59 (q62.run i))).b) (q54 (q58.run (q62.run i)) (q63 i)).a) : ℝ) ∨ LE.le
          (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q54 (q58.run (q62.run i)) (q63 i)).b) (q54
          (q58.run (q62.run i)) (q59 (q62.run i))).a)) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q54 (q58.run (q62.run i)) (q63 i)).b) (q54
          (q58.run (q62.run i)) (q59 (q62.run i))).a) : ℝ)) := (fun (q61 : NSA.Obj.El I) (q62 : Reidx q58.stage) (q63 : (i : ShelfModel.Sample) → q47 (q53.run (q58.run (q62.run i)))) (q64 : Rep q62.stage q61 q63) =>
        have q65 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q60 q62) q64 :); have q67 := (Rep.reidx (Rep.reidx (Rep.reidx q48 q53) q58) q62 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
        (fun i => q47 (q53.run (q58.run (q62.run i)))) (@Transfer.Prog.models_empty q62.stage) q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q50 _ (fun i => Stamp) q68
        (@Transfer.tr_std q62.stage Type Stamp) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q56 _ s _ (fun i => q54 (q58.run (q62.run i))) q69 (Rep.reidx (Rep.reidx q55 q58) q62) :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q57 _ (fun i => q59 (q62.run i)) q70 (Rep.reidx q60 q62) :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q50 s q57) _ q71 :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q50 _ (ieval s q57) _ (fun i => q54 (q58.run (q62.run i)) (q59 (q62.run i))) (@Transfer.Prog.models_empty q62.stage) q72 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _
        (Slot.I._proof_1 (ieval s q57)) _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ q66 _ (fun i => (q54 (q58.run (q62.run i)) (q59 (q62.run i))).toBand) (@Transfer.Prog.models_empty q62.stage) q74 :);
        have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 q66) _ q75 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _ (HB.b q66) _ (fun i => (q54 (q58.run (q62.run i)) (q59 (q62.run i))).b)
        (@Transfer.Prog.models_empty q62.stage) q76 :); let q79 := (Slot.I (ieval s q61) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q61 _ q63 q70 q64 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I q50 s q61) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q50 _ (ieval s q61) _ (fun i => q54 (q58.run (q62.run i)) (q63 i)) (@Transfer.Prog.models_empty q62.stage) q81 :);
        have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 (ieval s q61)) _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ q79 _ (fun i => (q54 (q58.run (q62.run i)) (q63 i)).toBand)
        (@Transfer.Prog.models_empty q62.stage) q83 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 q79) _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _ (HB.a q79) _ (fun i => (q54 (q58.run
        (q62.run i)) (q63 i)).a) q78 q85 :); have q87 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q86 :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 q79) _ q84 :); have q89 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q77 _ (HB.b q79) _ (fun i => (q54 (q58.run (q62.run i)) (q63 i)).b) (@Transfer.Prog.models_empty q62.stage) q88 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 q66) _ q75 :);
        have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _ (HB.a q66) _ (fun i => (q54 (q58.run (q62.run i)) (q59 (q62.run i))).a) q89 q90 :); have q92 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q91 :);
        (Transfer.tr_arrow _ (Slot.Apart (ieval s q57) (ieval s q61)) _ _ (Transfer.tr_not _ _ q65) (Transfer.tr_or _ _ _ _ q87 q92) :) :); (Transfer.tr_all _ _ (fun j => q57 ≠ j → Slot.Apart (ieval s q57) (ieval s j)) (fun i j =>
        ¬q59 i = j → (q54 (q58.run i) (q59 i)).b ≤ (q54 (q58.run i) j).a ∨ (q54 (q58.run i) j).b ≤ (q54 (q58.run i) (q59 i)).a) (Rep.reidx (Rep.reidx q48 q53) q58) q94 :) :); have q97 := (Transfer.tr_all _ _ (fun i =>
        ∀ (j : NSA.Obj.El I), i ≠ j → Slot.Apart (ieval s i) (ieval s j)) (fun i i_1 => ∀ (j : q47 (q53.run i)), ¬i_1 = j → (q54 i i_1).b ≤ (q54 i j).a ∨ (q54 i j).b ≤ (q54 i i_1).a) (Rep.reidx q48 q53) q96 :); have q157 := (Rep.reidx
        (Rep.reidx (Rep.reidx q156 q42) q45) q53 :); have q336 := (fun (q98 : Reidx q53.stage) (q99 : ∀ (i : ShelfModel.Sample) (i_1 j : q47 (q53.run (q98.run i))), ¬i_1 = j → (q54 (q98.run i) i_1).b ≤ (q54 (q98.run i) j).a ∨ (q54
        (q98.run i) j).b ≤ (q54 (q98.run i) i_1).a) => have q102 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ _ _ I _ (Rep.reidx q48 q53) q98))) :); have q144 := (Rep.reidx (Rep.reidx (Rep.reidx q143 q45) q53) q98 :); have q146 := (Rep.reidx (@Rep.reidx _ q36 _ _ _ (@Rep.reidx _ q36 _ _ _
        (@Rep.reidx _ q36 _ _ q34 q35 q42) q45) q53) q98 :); have q334 := (fun (q100 : ShelfModel.Sample → ℝ) (q101 : Rep q98.stage u q100) => have q333 := (fun (q103 : Reidx q98.stage) (q104 : ∀ (i : ShelfModel.Sample), Finite (q47
        (q53.run (q98.run (q103.run i))))) => have q105 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _ u _ (fun i => q100 (q103.run i)) (@Transfer.Prog.models_empty q103.stage) (Rep.reidx q101 q103) :); have q108 := (Rep.reidx
        (Rep.reidx (Rep.reidx q48 q53) q98) q103 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q47 (q53.run (q98.run (q103.run i)))) (@Transfer.Prog.models_empty q103.stage) q108 :);
        have q110 := (@Transfer.Prog.models_assumeProof q103.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) qi2 (fun i =>
        ⟨PUnit.unit, q47 (q53.run (q98.run (q103.run i)))⟩) q104 q109 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ qi2) _ q110 :); have q112 := (@Transfer.Prog.models_push q103.stage ((_ : PUnit.{1}) × Type)
        (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (HFinset.univ I) (fun i => ⟨PUnit.unit, q47 (q53.run (q98.run (q103.run i)))⟩) (fun
        (i : ShelfModel.Sample) => @Finset.univ (q47 (q53.run (q98.run (q103.run i)))) (Fintype.ofFinite (q47 (q53.run (q98.run (q103.run i)))))) q109 q111 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 I
        (HFinset.univ I)) _ q112 :); have q114 := (@Transfer.Prog.models_push q103.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty I) q106 (fun i => ⟨PUnit.unit, q47 (q53.run (q98.run (q103.run i)))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (q47 (q53.run (q98.run (q103.run i)))) (@Finset.univ (q47 (q53.run
        (q98.run (q103.run i)))) (Fintype.ofFinite (q47 (q53.run (q98.run (q103.run i))))))) q109 q113 :);
        have q135 : (∀ (q115 : NSA.Obj.El I) (q116 : Reidx q103.stage) (q117 : (i : ShelfModel.Sample) → q47 (q53.run (q98.run (q103.run (q116.run i))))), Rep q116.stage (α := fun (i : ShelfModel.Sample) => q47 (q53.run (q98.run (q103.run
          (q116.run i))))) q115 q117 → Rep q116.stage (α := fun (i : ShelfModel.Sample) => ℝ) (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) =>
          HMul.hMul (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) q77 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) q77 Transfer.Prog.empty (Slot.t (ieval s q115))) (Slot.ell
          (ieval s q115))) q77 (q134 (Slot.t (ieval s q115)) (Slot.ell (ieval s q115)))) fun (i : ShelfModel.Sample) => HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q54 (q98.run
          (q103.run (q116.run i))) (q117 i)).t) (Band.ell (q54 (q98.run (q103.run (q116.run i))) (q117 i)).toBand)).1.2 (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q54 (q98.run (q103.run
          (q116.run i))) (q117 i)).t) (Band.ell (q54 (q98.run (q103.run (q116.run i))) (q117 i)).toBand)).2) := (fun (q115 : NSA.Obj.El I) (q116 : Reidx q103.stage) (q117 : (i : ShelfModel.Sample) → q47 (q53.run (q98.run (q103.run
        (q116.run i))))) (q118 : Rep q116.stage q115 q117) => let q119 := (ieval s q115 :); have q120 := (@instMulHy._proof_1 ℝ Real.instMul (Slot.t q119) (Slot.ell q119) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ (fun i => q47 (q53.run (q98.run (q103.run (q116.run i))))) (@Transfer.Prog.models_empty q116.stage) (Rep.reidx q108 q116) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q50 _ (fun i => Stamp) q121 (@Transfer.tr_std q116.stage Type Stamp) :); have q123 := (Rep.reidx (Rep.reidx (Rep.reidx q55 q98) q103) q116 :); have q124 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q56 _ s _ (fun i => q54 (q98.run (q103.run (q116.run i)))) q122 q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q115 _ q117 q124 q118 :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I q50 s q115) _ q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q50 _ q119 _ (fun i => q54 (q98.run (q103.run (q116.run i))) (q117 i)) (@Transfer.Prog.models_empty q116.stage) q126 :);
        have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 q119) _ q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _ (Slot.t q119) _ (fun i => (q54 (q98.run (q103.run (q116.run i))) (q117 i)).t)
        (@Transfer.Prog.models_empty q116.stage) q128 :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 q119) _ q127 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I q119) _ (fun i =>
        (q54 (q98.run (q103.run (q116.run i))) (q117 i)).toBand) (@Transfer.Prog.models_empty q116.stage) q130 :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (Slot.I q119)) _ q131 :);
        have q133 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _ (Slot.ell q119) _ (fun i => Band.ell (q54 (q98.run (q103.run (q116.run i))) (q117 i)).toBand) q129 q132 :); (Transfer.Prog.rep_read _ _ _ _ _ q120 _ q133 :) :);
        have q136 := (opackOn_rep _ _ (fun i => Slot.mu (ieval s i)) _ _ (fun i i_1 => (q54 (q98.run (q103.run i)) i_1).t * Band.ell (q54 (q98.run (q103.run i)) i_1).toBand) q108 (@Transfer.tr_std q103.stage Type ℝ) q135 (HFinset.pred
        (HMeasure.supp q106)) :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I q77) _ q107 _ (fun i i_1 => (q54 (q98.run (q103.run i)) i_1).t * Band.ell (q54 (q98.run (q103.run i)) i_1).toBand) q114 q136 :);
        have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 I q106 q107) _ q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _ (hsum fun i => Slot.mu (ieval s i)) _ (fun (i : ShelfModel.Sample) =>
        @FMeasure.eval (q47 (q53.run (q98.run (q103.run i)))) (@FMeasure.count (q47 (q53.run (q98.run (q103.run i)))) (@Finset.univ (q47 (q53.run (q98.run (q103.run i)))) (Fintype.ofFinite (q47 (q53.run (q98.run (q103.run i)))))))
        (fun i_1 => (q54 (q98.run (q103.run i)) i_1).t * Band.ell (q54 (q98.run (q103.run i)) i_1).toBand)) q105 q138 :); have q140 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q139 :); have q148 := (Rep.reidx
        (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x q43 q44 q45) q53) q98) q103 :); have q174 := (Rep.reidx (Rep.reidx (Rep.reidx q173 q53) q98) q103 :); have q332 := (fun (q141 : Reidx q103.stage)
        (q142 : ∀ (i : ShelfModel.Sample), @LE.le ℝ _ (q100 (q103.run (q141.run i))) (@FMeasure.eval (q47 (q53.run (q98.run (q103.run (q141.run i))))) (@FMeasure.count (q47 (q53.run (q98.run (q103.run (q141.run i))))) (@Finset.univ (q47
        (q53.run (q98.run (q103.run (q141.run i))))) (Fintype.ofFinite (q47 (q53.run (q98.run (q103.run (q141.run i)))))))) (fun i_1 => (q54 (q98.run (q103.run (q141.run i))) i_1).t * Band.ell (q54 (q98.run (q103.run
        (q141.run i))) i_1).toBand))) => have q145 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run
        (q141.run i))))))))))))) (@Transfer.Prog.models_empty q141.stage) (Rep.reidx (Rep.reidx q144 q103) q141) :); have q147 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q36 _ b.R.val _ (fun i => q34 (q42.run
        (q45.run (q53.run (q98.run (q103.run (q141.run i))))))) q145 (Rep.reidx (Rep.reidx q146 q103) q141) :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q43
        (q45.run (q53.run (q98.run (q103.run (q141.run i)))))) q147 (Rep.reidx q148 q141) :); have q150 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Row ρ.1.1.2 ρ.2) _ _ q149 :); have q158 := (Rep.reidx (Rep.reidx
        (Rep.reidx q157 q98) q103) q141 :); have q331 := (fun (q151 : Reidx q141.stage) (q152 : (i : ShelfModel.Sample) → Production.Row (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run
        (q141.run (q151.run i)))))))))))))) (q43 (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run i)))))))) (q153 : Rep q151.stage d q152) => have q154 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _
        (fun i => Production.frame (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run i))))))))))))))) (@Transfer.Prog.models_empty q151.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q151.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx
        (Rep.reidx q144 q103) q141) q151))) :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q36 _ b.R.val _ (fun i => q34 (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run i)))))))) q154
        (@Rep.reidx _ q36 _ _ _ (Rep.reidx (Rep.reidx q146 q103) q141) q151) :); have q159 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q36 _ ((String z).val) _ (fun i => q13 (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run
        (q53.run (q98.run (q103.run (q141.run (q151.run i)))))))))))) q155 (Rep.reidx q158 q151) :); have q160 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q159 :); have q221 := (Rep.reidx (Rep.reidx
        (Rep.reidx q101 q103) q141) q151 :); have q330 := (fun (q161 : Reidx q151.stage) (q162 : (i : ShelfModel.Sample) → Shape.Hom (q34 (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run i))))))))) (q13 (q16.run
        (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run i)))))))))))))) (q163 : Rep q161.stage f q162) => have q175 := (Rep.reidx (Rep.reidx (Rep.reidx q174 q141) q151) q161 :);
        have q197 := (fun (q165 : NSA.Obj.El I) (q166 : Reidx q161.stage) (q167 : (i : ShelfModel.Sample) → q47 (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q166.run i)))))))) (q168 : Rep q166.stage q165 q167) =>
        have q169 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run
        (q166.run i)))))))))))))))) (@Transfer.Prog.models_empty q166.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q144 q103) q141) q151) q161) q166) :);
        have q170 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q36 _ b.R.val _ (fun i => q34 (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q166.run i)))))))))) q169
        (@Rep.reidx _ q36 _ _ _ (@Rep.reidx _ q36 _ _ _ (@Rep.reidx _ q36 _ _ _ (Rep.reidx (Rep.reidx q146 q103) q141) q151) q161) q166) :); have q171 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2)
        (Pool z b.R) _ b.x _ (fun i => q43 (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q166.run i))))))))) q170 (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _
        (Rep.reidx q148 q141) q151) q161) q166) :); have q172 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.2).g) q15 _ ((String z).val) _ (fun i => q13 (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run
        (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q166.run i)))))))))))))) q171 (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (Rep.reidx q158 q151) q161) q166) :); have q179 := (Rep.reidx q175 q166 :);
        have q180 := (@Transfer.Prog.models_push.{2, 1} q166.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) × Shape (Production.frame ρ.1.1.2).g) (fun ρ =>
        Production.Panel ρ.1.1.1.2 ρ.2) q24 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => Shape (Production.frame ρ.1.1.2).g) q15
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
        (Production.frame ρ.2).g) q36 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) b.R.val) b.x) (String z).val) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p)
        (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2
        (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p)
        (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active
        (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q176) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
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
        (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q177) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val
        (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q178) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run
        (q166.run i)))))))))))))))⟩, q34 (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q166.run i)))))))))⟩, q43 (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q166.run i))))))))⟩, q13
        (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q166.run i)))))))))))))⟩) (fun i => q22 (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run
        (q151.run (q161.run (q166.run i)))))))))))) q172 (Rep.reidx q175 q166) :); have q181 := (Transfer.Prog.rep_read _ _ _ _ _ (@Swab._proof_7 z b) _ q180 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => StdWire) (fixed StdWire) _
        (Swab b) _ (fun i => { G := Production.Panel.Swab (q43 (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q166.run i))))))))) (q22 (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run
                                 (q161.run (q166.run i)))))))))))), group := Pi.addCommGroup }) (@Transfer.Prog.models_empty q166.stage) q181 :); have q183 := (Rep.reidx (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _
        (@Rep.reidx _ _ _ I _ q108 q141) q151) q161) q166 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q47 (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run
        (q166.run i)))))))) (@Transfer.Prog.models_empty q166.stage) q183 :); have q185 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q50 _ (fun i => Stamp) q184 (@Transfer.tr_std q166.stage Type Stamp) :);
        have q186 := (Rep.reidx (@Rep.reidx _ q56 _ s _ (@Rep.reidx _ q56 _ s _ (@Rep.reidx _ q56 _ s _ (Rep.reidx (Rep.reidx q55 q98) q103) q141) q151) q161) q166 :); have q187 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q56 _ s _ (fun i => q54 (q98.run (q103.run (q141.run (q151.run (q161.run (q166.run i))))))) q185 q186 :); have q188 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q165 _ q167 q187 q168 :);
        have q189 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q50 s q165) _ q188 :); have q190 := (Transfer.Prog.models_push _ (fun ρ => Production.Row ρ.1.1.1.1.2 ρ.1.1.2) (Desks b) _ d _ (fun i => q152 (q161.run
        (q166.run i))) q180 (@Rep.reidx _ _ _ d _ (@Rep.reidx _ _ _ d q152 q153 q161) q166) :); have q191 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q50 _ (ieval s q165) _ (fun i => q54 (q98.run (q103.run (q141.run (q151.run (q161.run
        (q166.run i)))))) (q167 i)) q190 q189 :); have q192 := (Transfer.Prog.rep_read _ _ _ _ _ (@rinseSet._proof_2 z b qi1 d (ieval s q165)) _ q191 :); have q193 := (@Transfer.Prog.models_push q166.stage ((_ : PUnit.{1}) × StdWire)
        (fun ρ => AddSubgroup ρ.2.G) (Solvent (Swab b)) (Transfer.Prog.push PUnit.{1} (fun ρ => StdWire) (fixed StdWire) Transfer.Prog.empty (Swab b)) (rinseSet b d (ieval s q165)) (fun i =>
        ⟨PUnit.unit, { G := Production.Panel.Swab (q43 (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q166.run i))))))))) (q22 (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run
                         (q161.run (q166.run i)))))))))))), group := Pi.addCommGroup }⟩) (fun i => Production.Panel.wash (q22 (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run
        (q166.run i)))))))))))) (q152 (q161.run (q166.run i))) (q54 (q98.run (q103.run (q141.run (q151.run (q161.run (q166.run i)))))) (q167 i))) q182 q192 :); have q194 := (Transfer.Prog.rep_read _ _ _ _ _ (@dye._proof_1 z b f) _
        (@Transfer.Prog.models_push _ _ _ q164 _ f _ _ q180 (@Rep.reidx _ q164 _ f q162 q163 q166)) :); have q195 := (@Transfer.Prog.models_push q166.stage ((ρ : (_ : PUnit.{1}) × StdWire) × AddSubgroup ρ.2.G) (fun ρ => ρ.1.2.G) (Wire.G
        (Swab b)) (Transfer.Prog.push ((_ : PUnit.{1}) × StdWire) (fun ρ => AddSubgroup ρ.2.G) (Solvent (Swab b)) (Transfer.Prog.push PUnit.{1} (fun ρ => StdWire) (fixed StdWire) Transfer.Prog.empty (Swab b)) (rinseSet b d (ieval s q165)))
        (dye b f) (fun i => ⟨⟨PUnit.unit, { G := Production.Panel.Swab (q43 (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q166.run i))))))))) (q22 (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run
                                              (q141.run (q151.run (q161.run (q166.run i)))))))))))), group := Pi.addCommGroup }⟩, Production.Panel.wash (q22 (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run
        (q161.run (q166.run i)))))))))))) (q152 (q161.run (q166.run i))) (q54 (q98.run (q103.run (q141.run (q151.run (q161.run (q166.run i)))))) (q167 i))⟩) (fun i => Production.Panel.dye (q43 (q45.run (q53.run (q98.run (q103.run (q141.run
        (q151.run (q161.run (q166.run i))))))))) (q22 (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q166.run i)))))))))))) (q162 (q166.run i))) q193 q194 :); (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q195 :) :); have q198 := (@Transfer.tr_all q161.stage I (fun i => q47 (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run i))))))) (fun i => wash b d (ieval s i) (dye b f)) (fun i i_1 =>
        Production.Panel.dye (q43 (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run i)))))))) (q22 (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run i)))))))))))
        (q162 i) ∈ Production.Panel.wash (q22 (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run i))))))))))) (q152 (q161.run i)) (q54 (q98.run (q103.run (q141.run (q151.run (q161.run i))))) i_1))
        (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q108 q141) q151) q161) q197 :); have q329 := (fun (q199 : Reidx q161.stage) (q200 : ∀ (i : ShelfModel.Sample) (i_1 : q47 (q53.run (q98.run (q103.run (q141.run
        (q151.run (q161.run (q199.run i)))))))), Production.Panel.dye (q43 (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run i))))))))) (q22 (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run
        (q141.run (q151.run (q161.run (q199.run i)))))))))))) (q162 (q199.run i)) ∈ Production.Panel.wash (q22 (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run i)))))))))))) (q152
        (q161.run (q199.run i))) (q54 (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run i)))))) i_1)) => have q201 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run
        (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run i)))))))))))))))) (@Transfer.Prog.models_empty q199.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (Rep.reidx (Rep.reidx q144 q103) q141) q151) q161) q199) :); have q202 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _ ((String z).val) _ (fun i => q13 (q16.run (q21.run (q28.run (q33.run (q42.run
        (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run i)))))))))))))) q201 (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (Rep.reidx q158 q151) q161) q199) :); have q206 := (Rep.reidx q175 q199 :);
        have q207 := (@Transfer.Prog.models_push.{2, 1} q199.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) q24 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Shape (Production.frame ρ.2).g) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (String z).val) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p)
        (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2
        (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p)
        (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active
        (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q203) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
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
        (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q204) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val
        (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q205) (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run
        (q199.run i)))))))))))))))⟩, q13 (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run i)))))))))))))⟩) (fun i => q22 (q28.run (q33.run (q42.run (q45.run (q53.run
        (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run i)))))))))))) q202 (Rep.reidx q175 q199) :); have q208 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.2).g) q36 _ b.R.val _ (fun i => q34 (q42.run
        (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run i)))))))))) q207 (@Rep.reidx _ q36 _ _ _ (@Rep.reidx _ q36 _ _ _ (@Rep.reidx _ q36 _ _ _ (Rep.reidx (Rep.reidx q146 q103) q141) q151) q161) q199) :);
        have q209 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q43 (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run i))))))))) q208
        (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _ (Rep.reidx q148 q141) q151) q161) q199) :); have q213 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q12.run (q16.run
        (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run i)))))))))))))))) (@Transfer.Prog.models_empty q199.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q144 q103) q141) q151) q161) q199) :); have q214 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q213 :); have q215 := (Transfer.Prog.models_push _ (fun ρ => Scenery)
        (fixed Scenery) _ (sceneOf q6) _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run i)))))))))))))))).toScenery)
        (@Transfer.Prog.models_empty q199.stage) q214 :); have q216 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 (sceneOf q6)) _ q215 :); have q217 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q210 _ (fun i => (q2
        (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run i)))))))))))))))).dial.n) (@Transfer.Prog.models_empty q199.stage) q216 :);
        have q218 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q210) _ q217 :); have q219 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _ q211 _ (fun i => Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run
        (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run i)))))))))))))))).dial.n) (@Transfer.Prog.models_empty q199.stage) q218 :); have q222 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q77 _ u _ (fun i => q100 (q103.run (q141.run (q151.run (q161.run (q199.run i)))))) (@Transfer.Prog.models_empty q199.stage) (Rep.reidx (Rep.reidx q221 q161) q199) :); have q223 := (Transfer.Prog.rep_read _ _ _ _ _
        (Playhouse.fold._proof_1 q5) _ q201 :); have q224 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _ (Playhouse.fold q5) _ (fun i => Scenery.fold (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run
        (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run i)))))))))))))))).toScenery) q222 q223 :); have q225 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _ q212 _ (fun i => q100 (q103.run (q141.run (q151.run (q161.run
        (q199.run i))))) - Scenery.fold (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run i)))))))))))))))).toScenery) q219
        (Transfer.Prog.rep_read _ _ _ _ _ q220 _ q224) :); have q226 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q211 q212) _ q225 :); have q227 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _ (q211 * q212) _
        (fun i => Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run i)))))))))))))))).dial.n * (q100 (q103.run (q141.run (q151.run
        (q161.run (q199.run i))))) - Scenery.fold (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run i)))))))))))))))).toScenery)) q209 q226 :);
        have q228 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.1.1.1.2) q164 _ f _ (fun i => q162 (q199.run i)) q227 (@Rep.reidx _ q164 _ f q162 q163 q199) :); have q229 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Production.Panel.Tight ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q228 :); have q239 := (Rep.reidx (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q108 q141) q151) q161) q199 :); have q245 := (Rep.reidx
        (@Rep.reidx _ q56 _ s _ (@Rep.reidx _ q56 _ s _ (@Rep.reidx _ q56 _ s _ (Rep.reidx (Rep.reidx q55 q98) q103) q141) q151) q161) q199 :); have q328 := (fun (q230 : Reidx q199.stage)
        (q231 : ∀ (i : ShelfModel.Sample), Production.Panel.Tight (q22 (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run i))))))))))))) (q43 (q45.run (q53.run (q98.run
        (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run i)))))))))) (Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run
        (q230.run i))))))))))))))))).dial.n * (q100 (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run i)))))) - Scenery.fold (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run
        (q141.run (q151.run (q161.run (q199.run (q230.run i))))))))))))))))).toScenery)) (q162 (q199.run (q230.run i)))) => have q232 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx
        (Rep.reidx q144 q103) q141) q151) q161) q199) q230 :); have q233 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run
        (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run i))))))))))))))))) (@Transfer.Prog.models_empty q230.stage) q232 :); have q234 := (Transfer.Prog.tr_readProp _ (fun ρ => Scenery.Curtained ρ.2.toScenery) _ _ q233 :);
        have q275 := (Rep.reidx (@Rep.reidx _ q36 _ _ _ (@Rep.reidx _ q36 _ _ _ (@Rep.reidx _ q36 _ _ _ (Rep.reidx (Rep.reidx q146 q103) q141) q151) q161) q199) q230 :); have q281 := (Rep.reidx (@Rep.reidx _ _ _ b.x _
        (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _ (Rep.reidx q148 q141) q151) q161) q199) q230 :); have q327 := (fun (q235 : Reidx q230.stage) (q236 : ∀ (i : ShelfModel.Sample), Scenery.Curtained (q2 (q7.run (q12.run (q16.run (q21.run
        (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run i)))))))))))))))))).toScenery) => have q278 := (Rep.reidx (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _
        (@Rep.reidx _ q15 _ _ _ (Rep.reidx q158 q151) q161) q199) q230) q235 :); have q284 := (Rep.reidx (@Rep.reidx _ _ _ d _ (@Rep.reidx _ _ _ d _ (@Rep.reidx _ _ _ d q152 q153 q161) q199) q230) q235 :); have q325 := (fun
        (q237 : Reidx q235.stage) (q238 : ∀ (i : ShelfModel.Sample), Score (Theater.P (Scenery.theater (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run
        (q199.run (q230.run (q235.run (q237.run i))))))))))))))))))).toScenery)) (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run
        (q235.run (q237.run i))))))))))))))))))).K0) => have q240 := (Rep.reidx (Rep.reidx (Rep.reidx q239 q230) q235) q237 :); have q246 := (Rep.reidx (Rep.reidx (Rep.reidx q245 q230) q235) q237 :); have q259 := (fun (q241 : NSA.Obj.El I)
        (q242 : Reidx q237.stage) (q243 : (i : ShelfModel.Sample) → q47 (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run (q242.run i)))))))))))) (q244 : Rep q242.stage q241 q243) =>
        have q247 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q47 (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run (q242.run i))))))))))))
        (@Transfer.Prog.models_empty q242.stage) (@Rep.reidx _ _ _ I _ q240 q242) :); have q248 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q50 _ (fun i => Stamp) q247
        (@Transfer.tr_std q242.stage Type Stamp) :); have q249 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q56 _ s _ (fun i => q54 (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run
        (q242.run i))))))))))) q248 (Rep.reidx q246 q242) :); have q250 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q241 _ q243 q249 q244 :); have q251 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I q50 s q241) _ q250 :); have q252 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q50 _ (ieval s q241) _ (fun i => q54 (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run
        (q242.run i)))))))))) (q243 i)) (@Transfer.Prog.models_empty q242.stage) q251 :); have q253 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 (ieval s q241)) _ q252 :); have q254 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q77 _ (Slot.t (ieval s q241)) _ (fun i => (q54 (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run (q242.run i)))))))))) (q243 i)).t) (@Transfer.Prog.models_empty q242.stage) q253 :);
        have q255 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run
        (q230.run (q235.run (q237.run (q242.run i)))))))))))))))))))) (@Transfer.Prog.models_empty q242.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q232 q235) q237) q242) :);
        have q256 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.fader._proof_1 q5) _ q255 :); have q257 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _ (Playhouse.fader q5) _ (fun i => Nat.cast (Scenery.N (q2 (q7.run (q12.run (q16.run
        (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run (q242.run i)))))))))))))))))))).toScenery)) q254 q256 :); (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q257 :) :); have q260 := (@Transfer.tr_all q237.stage I (fun i => q47 (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run i))))))))))) (fun i => Slot.t
        (ieval s i) ≤ Playhouse.fader q5) (fun i i_1 => (q54 (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run i))))))))) i_1).t ≤ Nat.cast (Scenery.N (q2 (q7.run (q12.run (q16.run (q21.run (q28.run
        (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run i))))))))))))))))))).toScenery)) q240 q259 :); have q287 := (Rep.reidx (@Rep.reidx _ q164 _ f _
        (@Rep.reidx _ q164 _ f _ (@Rep.reidx _ q164 _ f q162 q163 q199) q230) q235) q237 :); have q324 := (fun (q261 : Reidx q237.stage) (q262 : ∀ (i : ShelfModel.Sample) (i_1 : q47 (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run
        (q199.run (q230.run (q235.run (q237.run (q261.run i)))))))))))), (q54 (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run (q261.run i)))))))))) i_1).t ≤ Nat.cast (Scenery.N (q2 (q7.run (q12.run
        (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run (q261.run i)))))))))))))))))))).toScenery)) =>
        have q263 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty q261.stage) (@Rep.reidx _ _ _ I _ q240 q261)) :);
        have q264 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q47 (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run (q261.run i)))))))))))))
        (@Transfer.Prog.models_empty q261.stage) q263 :); have q265 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard I)) _ q264 :); have q266 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _ (hnatCast
        (hcard I)) _ (fun i => Nat.cast (Nat.card (q47 (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run (q261.run i)))))))))))))) (@Transfer.Prog.models_empty q261.stage) q265 :);
        have q267 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run
        (q230.run (q235.run (q237.run (q261.run i)))))))))))))))))))) (@Transfer.Prog.models_empty q261.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q232 q235) q237) q261) :);
        have q268 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.fader._proof_1 q5) _ q267 :); have q269 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _ (Playhouse.fader q5) _ (fun i => Nat.cast (Scenery.N (q2 (q7.run (q12.run (q16.run
        (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run (q261.run i)))))))))))))))))))).toScenery)) q266 q268 :);
        have q270 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q269 :); have q276 := (Rep.reidx (Rep.reidx (Rep.reidx q275 q235) q237) q261 :); have q282 := (Rep.reidx (Rep.reidx (Rep.reidx q281 q235) q237) q261 :);
        have q294 := (Rep.reidx (@Rep.reidx _ q24 _ _ _ (@Rep.reidx _ q24 _ _ _ (@Rep.reidx _ q24 _ _ _ q206 q230) q235) q237) q261 :); have q323 := (fun (q271 : Reidx q261.stage) (q272 : ∀ (i : ShelfModel.Sample), LE.le (α := ℝ) (Nat.cast
        (Nat.card (q47 (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run (q261.run (q271.run i))))))))))))))) (Nat.cast (Scenery.N (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run
        (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run (q261.run (q271.run i))))))))))))))))))))).toScenery))) => have q273 := (Rep.reidx (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q232 q235) q237) q261) q271 :); have q274 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run
        (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run (q261.run (q271.run i))))))))))))))))))))) (@Transfer.Prog.models_empty q271.stage) q273 :);
        have q277 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q36 _ b.R.val _ (fun i => q34 (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run
        (q261.run (q271.run i))))))))))))))) q274 (Rep.reidx q276 q271) :); have q279 := (Rep.reidx (Rep.reidx (Rep.reidx q278 q237) q261) q271 :); have q280 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) q36 _
        ((String z).val) _ (fun i => q13 (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run (q261.run
        (q271.run i))))))))))))))))))) q277 q279 :); have q283 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z b.R) _ b.x _ (fun i => q43 (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run
        (q161.run (q199.run (q230.run (q235.run (q237.run (q261.run (q271.run i)))))))))))))) q280 (Rep.reidx q282 q271) :); have q285 := (Rep.reidx (Rep.reidx (Rep.reidx q284 q237) q261) q271 :); have q286 := (Transfer.Prog.models_push _
        (fun ρ => Production.Row ρ.1.1.1.2 ρ.2) (Desks b) _ d _ (fun i => q152 (q161.run (q199.run (q230.run (q235.run (q237.run (q261.run (q271.run i)))))))) q283 q285 :); have q288 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q164 _ f _ (fun i => q162 (q199.run (q230.run (q235.run (q237.run (q261.run (q271.run i))))))) q286 (Rep.reidx (Rep.reidx q287 q261) q271) :); have q289 := (Transfer.Prog.rep_read _ _ _ _ _
        (@listen._proof_1 z b (String z) d f) _ q288 :); have q290 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _ (listen b d f) _ (fun i => Production.tOh (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run
        (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run (q261.run (q271.run i))))))))))))))))))))) (q43 (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run
        (q235.run (q237.run (q261.run (q271.run i)))))))))))))) (q152 (q161.run (q199.run (q230.run (q235.run (q237.run (q261.run (q271.run i)))))))) (q162 (q199.run (q230.run (q235.run (q237.run (q261.run (q271.run i))))))))
        (@Transfer.Prog.models_empty q271.stage) q289 :); have q298 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _ ((String z).val) _ (fun i => q13 (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run
        (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run (q261.run (q271.run i))))))))))))))))))) q274 q279 :); have q299 := (Rep.reidx q294 q271 :);
        have q300 := (@Transfer.Prog.models_push.{2, 1} q271.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) q24 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Shape (Production.frame ρ.2).g) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (String z).val) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p)
        (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2
        (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p)
        (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active
        (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q295) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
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
        (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q296) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val
        (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q297) (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run
        (q235.run (q237.run (q261.run (q271.run i))))))))))))))))))))⟩, q13 (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run (q261.run
        (q271.run i))))))))))))))))))⟩) (fun i => q22 (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run (q261.run (q271.run i))))))))))))))))) q298
        (Rep.reidx q294 q271) :); have q301 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.T) _ _ q300 :); have q302 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Voices z) _ (fun i => (q22 (q28.run (q33.run
        (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run (q261.run (q271.run i))))))))))))))))).T) (@Transfer.Prog.models_empty q271.stage) q301 :);
        have q303 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Voices z)) _ q302 :); have q304 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (Voices z)) _ (fun i => Nat.card (q22 (q28.run (q33.run (q42.run
        (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run (q261.run (q271.run i))))))))))))))))).T) (@Transfer.Prog.models_empty q271.stage) q303 :);
        have q305 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _ (strings z) _ (fun i => Nat.cast (Nat.card (q22 (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run
        (q237.run (q261.run (q271.run i))))))))))))))))).T)) (@Transfer.Prog.models_empty q271.stage) (Transfer.Prog.rep_read _ _ _ _ _ q293 _ q304) :); have q307 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _ 1 _ (fun i => 1)
        (@Transfer.Prog.models_empty q271.stage) (@Transfer.tr_std q271.stage ℝ 1) :); have q308 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 (sceneOf q6)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q271.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q271.stage) q273))) :);
        have q309 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q210 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run
        (q230.run (q235.run (q237.run (q261.run (q271.run i))))))))))))))))))))).dial.n) (@Transfer.Prog.models_empty q271.stage) q308 :); have q310 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q210) _ q309 :); have q311 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _ q211 _ (fun i => Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run
        (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run (q261.run (q271.run i))))))))))))))))))))).dial.n) q307 q310 :); have q312 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _ q291 _ (fun i =>
        1 / Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run (q261.run
        (q271.run i))))))))))))))))))))).dial.n) q305 (Transfer.Prog.rep_read _ _ _ _ _ q306 _ q311) :); have q313 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _ (strings z * q291) _ (fun i => Nat.cast (Nat.card (q22 (q28.run (q33.run
        (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run (q261.run (q271.run i))))))))))))))))).T) * (1 / Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run
        (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run (q261.run (q271.run i))))))))))))))))))))).dial.n)) q290 (Transfer.Prog.rep_read _ _ _ _ _ q292 _ q312) :);
        have q314 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q313 :); have q321 : (∀ (q315 : ShelfModel.Sample), Production.tOh (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run
                                                                                        (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run (q261.run (q271.run q315))))))))))))))))))))) (q43 (q45.run (q53.run
                                                                                        (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run (q261.run (q271.run q315)))))))))))))) (q152 (q161.run
                                                                                        (q199.run (q230.run (q235.run (q237.run (q261.run (q271.run q315)))))))) (q162 (q199.run (q230.run (q235.run (q237.run (q261.run
                                                                                        (q271.run q315))))))) ≤ Nat.cast (Nat.card (q22 (q28.run (q33.run (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run
                                                                                        (q230.run (q235.run (q237.run (q261.run (q271.run q315))))))))))))))))).T) * (1 / Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q33.run
                                                                                        (q42.run (q45.run (q53.run (q98.run (q103.run (q141.run (q151.run (q161.run (q199.run (q230.run (q235.run (q237.run (q261.run
                                                                                        (q271.run q315))))))))))))))))))))).dial.n)) := (fun (q315 : ShelfModel.Sample) => let q316 := (q237.run (q261.run (q271.run q315)) :);
        let q317 := (q230.run (q235.run q316) :); let q318 := (q151.run (q161.run (q199.run q317)) :); let q319 := (q141.run q318 :); (@q0 _ _ _ _ _ _ _ (q99 (q103.run q319)) _ (q104 q319) (q142 q318) _ _ (q200 q317) (q231 (q235.run q316))
        (q236 q316) (q238 (q261.run (q271.run q315))) (q262 (q271.run q315)) (q272 q315) :) :); (Transfer.doneBase q271.stage _ (Transfer.finish _ _ q314 q321) :) :); (Transfer.dischargeProof _ _ _ sm _ q270 q323 :) :);
        (Transfer.dischargeProof _ _ _ th _ q260 q324 :) :); (Transfer.dischargeProof _ _ _ t _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ q4 _ _ _ q232 q235))) q325 :) :); (Transfer.dischargeProof _ _ _ c _ q234 q327 :) :); (Transfer.dischargeProof _ _ _ h _ q229 q328 :) :); (Transfer.dischargeProof _ _ _ w _ q198 q329 :) :);
        (Transfer.discharge _ _ q164 _ _ q160 q330 :) :); (Transfer.discharge _ _ (Desks b) _ _ q150 q331 :) :); (Transfer.dischargeProof _ _ _ reach _ q140 q332 :) :); (Transfer.dischargeProof _ _ _ qi2 _ q102 q333 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q98.stage Type ℝ) q334 :) :); (Transfer.dischargeProof _ _ _ sep _ q97 q336 :) :); (Transfer.discharge _ _ q56 _ _ q52 q337 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q45.stage (Type 1) Type) q338 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q43 q43 q44 q44) q340 :) :); (Transfer.discharge _ _ (Pool z b.R) _ _ q41 q342 :) :);
        (Transfer.discharge _ _ q36 _ _ q32 q343 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q22 q22 q23 q23) q344 :) :); (Transfer.discharge _ _ _ _ _ q20 q346 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ q15 _ _ _ q13 q13 q14 q14) q347 :) :); (Transfer.discharge _ _ q15 _ _ q11 q349 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q350 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q352 :)
      exact Transfer.doneClose _ _ q354); rename_i qc0 qi2; clear I qc0 qi2 u d f h c t sm s ls spot sep reach w th; intro P S F capture x I s sep u _ reach d f w h c t th sm)
  let := t.laws
  let := Fintype.ofFinite I
  exact F.washed_out ⟨sm,th,fun _ _ h => sep _ _ h,by simpa using reach⟩ c h w

set_option maxHeartbeats 4000000 in
/-- If color of the cube listener is eventually (on desks)
 simultaneously silent at slots reaching its width, it reads zero at the pin.
 Uses reflection on desks and `washed`. -/
lemma kill_cube {u g} (hu : z.Size u) (ls : Legal s)
    (spot : ∀ i, z.Spot (s i))
    (sep : ∀ i j, i ≠ j → (s i).Apart (s j))
    (reach : u ≤ hsum (fun i => (s i).mu))
    (pr : z.Projects b.x (z.lot (z.cubeKey u)) g)
    (wash : ∀ᶠ d in b.rows, ∀ i, b.wash d (s i) (b.dye (z.pull.comp g))) :
    z.C.act (z.pull.comp g) b.a = 0 := by
  obtain ⟨d,l,w⟩ := (b.late.and wash).exists
  suffices away : b.listen d (z.pull.comp g) ≤ z.strings * (1/z.n) from
    b.reflect l _ (by (set_option backward.isDefEq.respectTransparency false in
                       have q2 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                       let q5 := Tropic.Step.one q4
                       have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 300000000) (Q 400000000) q5) (@Iff.refl _) (Q_gap q2)
                       let q7 := (Playhouse.high z.toPlayhouse).toSettings
                       have q8 := Tropic.Step.cmp_link q4 (Scale.v q7.h) (Q 400000000) q5 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                       let q9 := Tropic.Mag.join q4 (Q 510000001) (Ej 50)
                       let q10 := Tropic.Step.cost q4 (Scale.v (EjS 50))
                       let q11 := Tropic.Step.cost q4 (Scale.v (G z))
                       let q12 := Q 700000000
                       let q13 := listen b d (Knobs.Arr.comp (pull z) g) - 0
                       let q14 := max q13 0
                       let q15 : (NSA.Obj.El (fixed ℝ)) := 1 / hnatCast (Playhouse.n z.toPlayhouse)
                       let q16 := strings z * q15
                       let q17 : (Hy ℝ) := hnatCast q7.T
                       let q18 := Tropic.Op.sub q4 q14 (Tropic.Step.zero q4)
                       let q19 := Scale.v q7.sharp
                       have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       let q21 : (Tropic.Basis q4) := { base := 43, env := Tropic.fork q4 13 (Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v (EjS 50))) (Tropic.fork q4 4
                                                          (Tropic.fork q4 3 (fun h => q11) fun h => Scale.v (G z)) (Tropic.fork q4 5 (fun h => q12) fun h => q14))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => hnatCast
                                                          (Playhouse.n z.toPlayhouse)) (Tropic.fork q4 8 (fun h => Tropic.Op.inv q4 (hnatCast (Playhouse.n z.toPlayhouse))) fun h => strings z)) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h =>
                                                          q15) fun h => q16) (Tropic.fork q4 12 (fun h => q17) fun h => q17 ^ 4)))) (Tropic.fork q4 20 (Tropic.fork q4 16 (Tropic.fork q4 14 (fun h => q18) (Tropic.fork q4 15 (fun h =>
                         Q 510000001) fun h => Tropic.Step.cost q4 (Q 510000001))) (Tropic.fork q4 18 (Tropic.fork q4 17 (fun h => q19) fun h => Tropic.Op.sub q4 q19 (Scale.v (EjS 50))) (Tropic.fork q4 19 (fun h => q13) fun h =>
                         Tropic.Step.zero q4))) (Tropic.fork q4 23 (Tropic.fork q4 21 (fun h => listen b d (Knobs.Arr.comp (pull z) g)) (Tropic.fork q4 22 (fun h => Tropic.Op.sub q4 q14 q13) fun h => Tropic.Op.sub q4 (listen b d
                         (Knobs.Arr.comp (pull z) g)) q16)) (Tropic.fork q4 25 (Tropic.fork q4 24 (fun h => Tropic.Op.sub q4 q5 (strings z)) fun h => Tropic.Op.sub q4 q17 q12) (Tropic.fork q4 26 (fun h => 2) fun h => Tropic.Op.sub q4 2
                         (Scale.v (G z)))))) }
                       have q22 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q21 1 q5 43 rfl rfl)
                       have q23 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q9 _ q22) 4
                       have q26 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q22)
                       have q27 := Tropic.spot_intro q4 q21 4 (Scale.v (G z)) 43 rfl rfl
                       let q29 := Tropic.Step.two q4
                       have q30 := Tropic.spot_intro q4 q21 7 (hnatCast (Playhouse.n z.toPlayhouse)) 43 rfl rfl
                       have q32 := @Iff.mp _ (¬Tropic.Cmp q4 q19 q17 q5) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q7))
                       have q34 := fun (q31 : (Tropic.Good q4 false false (q17 ^ 4) :)) => have q33 := (@Iff.mp (Tropic.Good q4 false false (q17 ^ 4) :) (Tropic.Good q4 false false q17) (@Tropic.Step.pow_zero_link q4 q17 _ 3 rfl) q31 :);
                         (Tropic.Step.cmp_z _ _ _ _ q32 q33 :)
                       have q35 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q22) 4
                       have q36 := Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q22)
                       have q39 := fun (q37 : Tropic.Good q4 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q37)
                       have q43 := @Iff.mp _ (¬Tropic.Cmp q4 q19 (hnatCast (Playhouse.n z.toPlayhouse)) (q17 ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q7))
                       have q44 := Tropic.Mag.ofInv _ _ _ _ q30 _ _ (@Tropic.spot_intro q4 q21 8 _ 43 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q43)
                       have q45 := Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q44)
                       have q46 := Tropic.spot_intro q4 q21 9 (strings z) 43 rfl rfl
                       have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 q13 _ (@Tropic.spot_intro q4 q21 19 q13 43 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 20 _ 43 rfl rfl) _ _
                         (@Tropic.spot_intro q4 q21 21 _ 43 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 22 _ 43 rfl rfl) q13 _ (@Tropic.spot_intro q4 q21 19 q13 43 rfl rfl) q14 _
                         (Tropic.spot_intro q4 q21 6 q14 43 rfl rfl) (@Tropic.Op.subRow q4 q14 q13))
                       have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 q18 _ (Tropic.spot_intro q4 q21 14 q18 43 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 20 _ 43 rfl rfl) q14 _
                         (Tropic.spot_intro q4 q21 6 q14 43 rfl rfl) (@Tropic.Op.subRow q4 q14 _))) _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 23 _ 43 rfl rfl) q16 _ (Tropic.spot_intro q4 q21 11 q16 43 rfl rfl) _ _
                         (@Tropic.spot_intro q4 q21 21 _ 43 rfl rfl) (@Tropic.Op.subRow q4 _ q16))
                       have q50 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q48 _ q49)
                       have q51 := Tropic.spot_intro q4 q21 20 (Tropic.Step.zero q4) 43 rfl rfl
                       have q52 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
                       have q53 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ q51 (Tropic.Step.of_zero _ _ false q52)
                       have q54 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 20)) q53 2
                       have q56 := Tropic.Lin.ofZero _ _ false q14 _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 q18 _ (Tropic.spot_intro q4 q21 14 q18 43 rfl rfl) _ _ q51 q14 _ (Tropic.spot_intro q4 q21 6 q14 43 rfl rfl)
                         (@Tropic.Op.subRow q4 q14 _)))
                       have q57 := Tropic.Lin.ofGood _ _ false q14 false _ _ q51 rfl
                       have q67 := Tropic.spot_intro q4 q21 23 (Tropic.Op.sub q4 (listen b d (Knobs.Arr.comp (pull z) g)) q16) 43 rfl rfl
                       have q68 := Tropic.Op.leSub q4 (listen b d (Knobs.Arr.comp (pull z) g)) q16
                       have q69 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (listen b d (Knobs.Arr.comp (pull z) g)) q16)) q68 away
                       have q87 := Tropic.spot_intro q4 q21 24 (Tropic.Op.sub q4 q5 (strings z)) 43 rfl rfl
                       have q88 := @Iff.mp (1 ≤ strings z) (Tropic.Good q4 true true (Tropic.Op.sub q4 q5 (strings z))) (Tropic.Op.leSub q4 q5 (strings z)) (@And.left _ _ (@strings_spec z))
                       have q92 := fun (q86 : ¬Tropic.Promo q4 true q5 (strings z)) => have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q46 q86) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q87 q88) :); have q90 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q21 _ q5 _ (@Tropic.Lin.radd q4 q21 _ _
                         (@Tropic.spot_intro q4 q21 24 _ 43 rfl rfl) _ _ q46 q5 _ (Tropic.spot_intro q4 q21 1 q5 43 rfl rfl) (@Tropic.Op.subRow q4 q5 _))) _ q89 :);
                         (Tropic.Lin.finish q4 q21 true q5 true (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.spot_intro q4 q21 1 q5 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 24))
                            (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 43 24))))) q90 0 (@Tropic.checked q4 q21 _ 43 rfl rfl) (Tropic.Step.pos_one q4) :)
                       have q93 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q92)
                       have q98 := Tropic.Mag.ofUnit _ _ q19 _ (@Tropic.Mag.negUnit q4 q21 _ (@Tropic.Mag.ofPow q4 q21 q17 _ (@Tropic.spot_intro q4 q21 12 q17 43 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 13 _ 43 rfl rfl) 4 rfl
                         (@Tropic.Step.cmp_z q4 q19 q17 q5 q32)))
                       have q99 := Tropic.Mag.strong _ _ q19 _ _ _ (Tropic.spot_intro q4 q21 1 q5 43 rfl rfl) _ _ (Tropic.spot_intro q4 q21 5 q12 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q8
                       have q101 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 25 _ 43 rfl rfl) q12 _ (Tropic.spot_intro q4 q21 5 q12 43 rfl rfl) q17 _
                         (Tropic.spot_intro q4 q21 12 q17 43 rfl rfl) (@Tropic.Op.subRow q4 q17 q12)))
                       have q103 := Tropic.spot_intro q4 q21 25 (Tropic.Op.sub q4 q17 q12) 43 rfl rfl
                       have q104 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q17 q12) (@QN_cast _))
                       have q107 := fun (q100 : ¬Tropic.Cmp q4 q29 q12 q17) => have q102 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q21 12 q17 43 rfl rfl) q100 :); have q105 := (Tropic.Lin.plus _ _ _ _
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))) q102 (Tropic.Pack.spot (Nat.pow 43 25)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q103 q104) :);
                         (Tropic.Lin.finish q4 q21 true q12 true (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.spot_intro q4 q21 5 q12 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 43 25)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.spot
                            (Nat.pow 43 25)))) (Tropic.Lin.plus _ _ _ _ _ q101 _ q105) 0 (@Tropic.checked q4 q21 _ 43 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q12) (@And.left _ _ (@Q_large _))) :)
                       have q108 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 700000000 rfl
                       have q109 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 510000001) q12 q5) (@Iff.refl _) (Q_gap q108)
                       have q110 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 5 q12 43 rfl rfl) _ _ (Tropic.spot_intro q4 q21 12 q17 43 rfl rfl) (Classical.byContradiction q107) (Tropic.Step.cmp_z _ _ _ _ q109)
                         (Tropic.Mag.twoMark q4 q19)
                       have q111 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q99 4) _ (Tropic.Mag.times _ _ _ _ q110 4)
                       have q114 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q4 q21 q15 _ (Tropic.spot_intro q4 q21 10 q15 43 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 8 _ 43 rfl rfl) 1 1 (@Tropic.Op.scaleMul q4 q5 _ q15 1 1
                         (@Tropic.Op.divRow q4 q5 _) (@Tropic.Op.oneRow q4)))
                       have q120 := fun (q118 : ¬Tropic.Good q4 true false (strings z)) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q92) (Tropic.Step.sign_cover _ _ q118)
                       have q133 := Tropic.checked q4 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 20)) (Tropic.Pack.spot (Nat.pow 43 14)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 6)) 1))) 43 rfl rfl
                       have q143 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 q21 _ (@Tropic.Lin.rscale q4 q21 _ _ (@Tropic.spot_intro q4 q21 26 _ 43 rfl rfl) q5 _ (Tropic.spot_intro q4 q21 1 q5 43 rfl rfl) 1 2
                         (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 27 _ 43 rfl rfl) _ _ q27 _ _ (@Tropic.spot_intro q4 q21 26 _ 43 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                       have q144 := Tropic.spot_intro q4 q21 27 (Tropic.Op.sub q4 2 (Scale.v (G z))) 43 rfl rfl
                       have q145 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v (G z)))) (Tropic.Op.leSub q4 2 (Scale.v (G z))) (Scale.two_le (View.level z.v))
                       have q148 := fun (q142 : ¬Tropic.Promo q4 true q5 (Scale.v (G z))) => have q146 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q27 q142)
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q144 q145) :);
                         (Tropic.Lin.finish q4 q21 true q5 true (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.spot_intro q4 q21 1 q5 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                            (Nat.pow 43 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 27)) (Tropic.Pack.spot (Nat.pow 43 4)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27)))))
                            (Tropic.Lin.plus _ _ _ _ _ q143 _ q146) 1 (@Tropic.checked q4 q21 _ 43 rfl rfl) (Tropic.Step.pos_one q4) :)
                       have q149 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q148)
                       have q150 := Tropic.spot_intro q4 q21 2 (Scale.v (EjS 50)) 43 rfl rfl
                       have q152 := Tropic.Mag.ofUnit _ _ q29 _ (Tropic.Mag.negUnit _ _ _ q22)
                       have q155 := fun (q153 : Tropic.Good q4 false false q10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q153)
                       have q162 := Tropic.Lin.ofGood _ _ false q19 true _ _ (@Tropic.spot_intro q4 q21 18 _ 43 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q19 _) rfl)
                       have q165 := @Iff.mp _ (¬Tropic.Cmp q4 q29 q19 q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q7))
                       have q167 := fun (q160 : ¬Tropic.Cmp q4 q29 q19 (Scale.v (EjS 50))) => have q161 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q150 q160 :); have q163 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 43 2))) q161 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))) q162 :); have q164 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q21 _ q19 _ (@Tropic.Lin.radd q4 q21 _ _
                         (@Tropic.spot_intro q4 q21 18 _ 43 rfl rfl) _ _ q150 q19 _ (Tropic.spot_intro q4 q21 17 q19 43 rfl rfl) (@Tropic.Op.subRow q4 q19 _))) _ q163 :);
                         (Tropic.Lin.finish q4 q21 false q19 true (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.spot_intro q4 q21 17 q19 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 18))
                            (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 43 18))))) q164 0 (@Tropic.checked q4 q21 _ 43 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q165) :)
                       have q168 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q167) (Tropic.Step.cmp_z _ _ _ _ q165)
                       have q169 := Tropic.Mag.weak _ _ _ q29 _ _ q150 _ _ (Tropic.spot_intro q4 q21 0 q10 43 rfl rfl) (Tropic.Step.cost_lb q4 (Scale.v (EjS 50))) q168 (Tropic.Mag.rootMark q4 q29)
                       have q170 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 17 q19 43 rfl rfl) _ _ q150 (Classical.byContradiction q167) (Tropic.Step.cmp_z _ _ _ _ q165) (Tropic.Mag.rootMark q4 q29)
                       have q172 := Tropic.checked q4 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17))))))) 43 rfl rfl
                       have q174 := fun (q151 : Tropic.Cmp q4 q29 q10 q5) => have q156 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q10 43 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q5 43 rfl rfl) q151 q155
                         (Tropic.Mag.rootMark q4 q29) :); have q157 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q10 43 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q152 _ q156) (@Tropic.checked q4 q21 _ 43 rfl rfl) :);
                         have q158 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q10 43 rfl rfl) q157 :); have q159 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q22) _ q158 :);
                         have q171 := (Tropic.Mag.plus _ _ _ _ q159 _ (Tropic.Mag.plus _ _ _ _ q169 _ q170) :); have q173 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 1 q5 43 rfl rfl) _ _
                         (Tropic.spot_intro q4 q21 17 q19 43 rfl rfl) q165 q8 _ q171 q172 :); (Tropic.Mag.finish _ _ q173 :)
                       have q175 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q4 q21 0 q10 43 rfl rfl) _ _ q150 (Tropic.Step.cost_ub _ _ q174) q155 (Tropic.Mag.twoMark q4 q9)
                       have q176 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q9)
                       have q177 := Tropic.Mag.weak _ _ _ _ _ _ q150 _ _ (Tropic.spot_intro q4 q21 1 q5 43 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q168 q176
                       have q178 := Tropic.Mag.plus _ _ _ _ q26 _ (Tropic.Mag.plus _ _ _ _ q175 _ q177)
                       have q179 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q10 43 rfl rfl) _ q178 (@Tropic.checked q4 q21 _ 43 rfl rfl)
                       have q180 := Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q4 q21 1 q5 43 rfl rfl) (And.right (View.range z.v)) (Tropic.Step.cmp_link _ q29 _ _ q149 q8) q179
                       have q186 := Tropic.Mag.ofUnit _ _ q9 _ (@Tropic.Mag.negUnit q4 q21 _ (@Tropic.Mag.ofPow q4 q21 q17 _ (Tropic.spot_intro q4 q21 12 q17 43 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 13 _ 43 rfl rfl) 4 rfl
                         (@Tropic.Step.cmp_z q4 q19 q17 q5 q32)))
                       have q189 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q4 q21 q9 q19 _ _ (@Tropic.spot_intro q4 q21 13 _ 43 rfl rfl) _ _ q30 q43 q34) _ (@Tropic.Mag.plus q4 q21 q9 _ (@Tropic.Mag.times q4 q21 q9 _
                         (@Tropic.Mag.strong q4 q21 q9 _ q5 _ (Tropic.spot_intro q4 q21 1 q5 43 rfl rfl) q12 _ (Tropic.spot_intro q4 q21 5 q12 43 rfl rfl) q109 q8) 3) _ (@Tropic.Mag.times q4 q21 q9 _ (@Tropic.Mag.weak q4 q21 q9 q29 q12 _
                         (Tropic.spot_intro q4 q21 5 q12 43 rfl rfl) q17 _ (Tropic.spot_intro q4 q21 12 q17 43 rfl rfl) (Classical.byContradiction q107) (Tropic.Step.cmp_z _ _ _ _ q109) (Tropic.Mag.twoMark q4 q9)) 4))
                       have q193 := Tropic.checked q4 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 1)) 4) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.swap (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 43 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                         (Tropic.Pack.spot (Nat.pow 43 12)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 43 13)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) 3) (Tropic.Pack.times
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 43 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14))
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))))))) 43 rfl rfl
                       have q195 := Tropic.spot_intro q4 q21 15 (Q 510000001) 43 rfl rfl
                       have q196 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 50) (Q 510000001) q5) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Ej_trigger _)))
                       have q197 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q9)
                       have q198 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q21 16 _ 43 rfl rfl) q197
                       have q199 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 510000001 rfl
                       have q200 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 510000000) (Q 510000001) q5) (@Iff.refl _) (Q_gap q199)
                       have q201 := Tropic.Mag.weak _ _ _ q29 _ _ q195 _ _ (@Tropic.spot_intro q4 q21 16 _ 43 rfl rfl) (Tropic.Step.cost_lb q4 (Q 510000001)) (Tropic.Step.cmp_z _ _ _ _ q200) (Tropic.Mag.twoMark q4 q9)
                       have q202 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q9 _ q22) _ (Tropic.Mag.plus _ _ _ _ q198 _ q201)
                       have q203 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 1 q5 43 rfl rfl) _ _ q195 q196 q8 _ q202 (@Tropic.checked q4 q21 _ 43 rfl rfl)
                       have q205 := fun (q1 : ¬AlmostLE (Scale.v (G z)) (listen b d (Knobs.Arr.comp (pull z) g)) 0) => have q25 := (fun (q24 : ¬Tropic.Cmp q4 (Scale.v (G z)) q5 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q24) :);
                         have q61 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) q8 :); have q63 := (fun (q55 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q14 q13)) => have q58 := (Tropic.Op.maxComp q4 q13
                         (Tropic.Step.zero q4) q55 :); have q59 := (Tropic.Lin.ofGood _ _ false q14 false _ _ (Tropic.spot_intro q4 q21 14 q18 43 rfl rfl) q58 :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 20)) q57
                         (Tropic.Pack.spot (Nat.pow 43 14)) q59 :); (Tropic.Lin.finish q4 q21 false q14 false (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro q4 q21 6 q14 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 20))
                         (Tropic.Pack.spot (Nat.pow 43 14)))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q60) 0 (@Tropic.checked q4 q21 _ 43 rfl rfl) q61 :) :); have q64 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q63) :);
                         have q65 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q4 q21 22 _ 43 rfl rfl) q64 :); have q78 := (fun (q73 : Tropic.Good q4 true true q18) => have q74 := (Tropic.Step.sign_zero _ q18
                         (Tropic.Op.maxY q4 q13 (Tropic.Step.zero q4)) q73 :); have q75 := (Tropic.Lin.ofGood _ _ false q14 false _ _ (Tropic.spot_intro q4 q21 14 q18 43 rfl rfl) q74 :); have q76 := (Tropic.Lin.plus _ _ _ _
                         (Tropic.Pack.spot (Nat.pow 43 20)) q57 (Tropic.Pack.spot (Nat.pow 43 14)) q75 :); (Tropic.Lin.finish q4 q21 false q14 false (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro q4 q21 6 q14 43 rfl rfl)
                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 43 20)) (Tropic.Pack.spot (Nat.pow 43 14)))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q76) 0 (@Tropic.checked q4 q21 _ 43 rfl rfl) q61 :) :); have q80 := (fun
                         (q47 : ¬Tropic.Promo q4 true q18 q16) => have q66 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q21 11 q16 43 rfl rfl) q47 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 43 11))) q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q67 q69) :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 43 22))) q65 _ q70 :); have q72 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q50 _ q54) _ q71 :); (Tropic.Lin.finish q4 q21 true q18 true (Tropic.Pack.spot (Nat.pow 43 14))
                         (Tropic.spot_intro q4 q21 14 q18 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 19))
                         (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 22)) (Tropic.Pack.spot (Nat.pow 43 19)))
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 23)) (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 21))))))
                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 20)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11)))
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 23)))))) q72 0 (@Tropic.checked q4 q21 _ 43 rfl rfl) q78 :) :); have q81 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q80) :); have q84 := (fun
                         (q82 : Tropic.Good q4 false false q18) => Tropic.Lin.finish q4 q21 false q14 false (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro q4 q21 6 q14 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 20)) (Tropic.Pack.spot
                         (Nat.pow 43 14)))) (@Tropic.Lin.plus q4 q21 _ q14 _ q56 _ (@Tropic.Lin.plus q4 q21 _ q14 _ q57 _ (@Tropic.Lin.ofGood q4 q21 _ q14 _ q18 _ (Tropic.spot_intro q4 q21 14 q18 43 rfl rfl) q82))) 0
                         (@Tropic.checked q4 q21 _ 43 rfl rfl) q61 :); have q85 := (Tropic.Mag.ofMul _ _ _ _ q46 _ _ (Tropic.spot_intro q4 q21 10 q15 43 rfl rfl) _ _ (Tropic.spot_intro q4 q21 11 q16 43 rfl rfl) rfl
                         (Tropic.Step.cmp_link _ q29 _ _ q81 q84) :); have q95 := (Tropic.Mag.ofUnit _ _ q19 _ q85 :); have q112 := (Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q4 q21 14 q18 43 rfl rfl) _ _
                         (Tropic.spot_intro q4 q21 11 q16 43 rfl rfl) q81 q84 (Tropic.Mag.twoMark q4 q19) :); have q123 := (fun (q117 : Tropic.Good q4 true true q15) => have q121 := (Tropic.Step.prod_sign q4
                         (strings z) q15 q16 rfl false true (Classical.byContradiction q120) q117 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q80) q121 :) :); have q125 := (fun (q113 : ¬Tropic.Cmp q4 q29 q15
                         (Tropic.Op.inv q4 (hnatCast (Playhouse.n z.toPlayhouse)))) => have q115 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q4 q21 8 _ 43 rfl rfl) q113 :); have q116 := (Tropic.Lin.plus _ _ _ _ _
                         (Tropic.Lin.ofZero _ _ true q15 _ q114) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8))) q115 :); (Tropic.Lin.finish q4 q21 true q15 true (Tropic.Pack.spot (Nat.pow 43 10))
                         (Tropic.spot_intro q4 q21 10 q15 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                         (Nat.pow 43 8)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8)))) q116 0 (@Tropic.checked q4 q21 _ 43 rfl rfl) q123 :) :); have q128 := (fun (q126 : Tropic.Good q4 false false q15) =>
                         have q127 := (Tropic.Step.prod_right q4 (strings z) q15 q16 rfl q126 :); (Tropic.Step.cmp_link _ q29 _ _ q81 q84 q127 :) :); have q129 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 10 q15 43 rfl rfl) _ _
                         (@Tropic.spot_intro q4 q21 8 _ 43 rfl rfl) (Classical.byContradiction q125) q128 (Tropic.Mag.twoMark q4 q19) :); have q135 := (fun (q130 : ¬Tropic.Cmp q4 q29 q14 q18) =>
                         have q131 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q21 14 q18 43 rfl rfl) q130 :); have q132 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 20)) q57 (Tropic.Pack.spot
                         (Nat.pow 43 14)) q131 :); (Tropic.Lin.finish q4 q21 false q14 false (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro q4 q21 6 q14 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 20)) (Tropic.Pack.spot
                         (Nat.pow 43 14)))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q132) 0 q133 q61 :) :); have q136 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 6 q14 43 rfl rfl) _ _ (Tropic.spot_intro q4 q21 14 q18 43 rfl rfl)
                         (Classical.byContradiction q135) q61 (Tropic.Mag.twoMark q4 q19) :); have q137 := (Tropic.Mag.plus _ _ _ _ q112 _ (Tropic.Mag.plus _ _ _ _ q129 _ q136) :); have q138 := (Tropic.Mag.plus _ _ _ _
                         (Tropic.Mag.plus _ _ _ _ q98 _ q111) _ q137 :); have q140 := (fun (q28 : Tropic.Cmp q4 q29 q11 q5) => have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 3 q11 43 rfl rfl) _ _
                         (Tropic.spot_intro q4 q21 1 q5 43 rfl rfl) q28 q39 (Tropic.Mag.twoMark q4 q19) :); have q41 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q21 3 q11 43 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q36 _ q40)
                         (@Tropic.checked q4 q21 _ 43 rfl rfl) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 1 q5 43 rfl rfl) _ _ (Tropic.spot_intro q4 q21 6 q14 43 rfl rfl)
                         (Classical.byContradiction q25) q8 q41 :); have q94 := (Tropic.Mag.weak _ _ _ _ _ _ q46 _ _ (Tropic.spot_intro q4 q21 1 q5 43 rfl rfl) (And.right (@And.right _ _ (@strings_spec z)))
                         (Tropic.Step.cmp_link _ q29 _ _ q93 q8) q41 :); have q96 := (Tropic.Mag.plus _ _ _ _ q45 _ (Tropic.Mag.plus _ _ _ _ q95 _ q94) :); have q97 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q35 _ q42) _ q96 :);
                         have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 q21 13 _ 43 rfl rfl) _ _ q30 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.bounds q7))) q34 _ (Tropic.Mag.plus _ _ _ _ q97 _ q138)
                         (@Tropic.checked q4 q21 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q139 :) :); have q141 := (Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q4 q21 3 q11 43 rfl rfl) _ _ q27 (Tropic.Step.cost_ub _ _ q140) q39
                         (Tropic.Mag.twoMark q4 q9) :); have q181 := (Tropic.Mag.plus _ _ _ _ q26 _ (Tropic.Mag.plus _ _ _ _ q141 _ q180) :); have q182 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q21 3 q11 43 rfl rfl) _ q181
                         (@Tropic.checked q4 q21 _ 43 rfl rfl) :); have q183 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 1 q5 43 rfl rfl) _ _ (Tropic.spot_intro q4 q21 6 q14 43 rfl rfl)
                         (Classical.byContradiction q25) q8 q182 :); have q184 := (Tropic.Mag.plus _ _ _ _ q183 _ (@Tropic.Mag.ofUnit q4 q21 q9 _ (Tropic.Mag.negUnit _ _ _ q44)) :); have q185 := (Tropic.Mag.weak _ _ _ _ _ _ q46 _ _
                         (Tropic.spot_intro q4 q21 1 q5 43 rfl rfl) (And.right (@And.right _ _ (@strings_spec z))) (Tropic.Step.cmp_link _ q29 _ _ q93 q8) q182 :); have q187 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q21 q9 _ q85) _
                         (Tropic.Mag.plus _ _ _ _ q185 _ q186) :); have q188 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q23 _ q184) _ q187 :); have q190 := (Tropic.Mag.weak _ _ _ q29 _ _
                         (Tropic.spot_intro q4 q21 14 q18 43 rfl rfl) _ _ (Tropic.spot_intro q4 q21 11 q16 43 rfl rfl) q81 q84 (Tropic.Mag.twoMark q4 q9) :); have q191 := (Tropic.Mag.plus _ _ _ _ q190 _ (@Tropic.Mag.plus q4 q21 q9 _
                         (@Tropic.Mag.weak q4 q21 q9 q29 q15 _ (Tropic.spot_intro q4 q21 10 q15 43 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 8 _ 43 rfl rfl) (Classical.byContradiction q125) q128 (Tropic.Mag.twoMark q4 q9)) _
                         (@Tropic.Mag.weak q4 q21 q9 q29 q14 _ (Tropic.spot_intro q4 q21 6 q14 43 rfl rfl) q18 _ (Tropic.spot_intro q4 q21 14 q18 43 rfl rfl) (Classical.byContradiction q135) q61 (Tropic.Mag.twoMark q4 q9))) :);
                         have q192 := (Tropic.Mag.plus _ _ _ _ q188 _ (Tropic.Mag.plus _ _ _ _ q189 _ q191) :); have q194 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 1 q5 43 rfl rfl) _ _
                         (Tropic.spot_intro q4 q21 5 q12 43 rfl rfl) q109 q8 _ q192 q193 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q194 q203) :)
                       exact Classical.byContradiction q205))
  refine b.washed ls spot sep reach ?_ w
  have h := z.cube_print hu
  have e := z.cube_width u
  have c := z.curtain
  (suffices q0 : ∀ (P : Production) (S : Shape (Production.frame P).g) (F : Production.Panel P S) (capture : Shape (Production.frame P).g) (x : Bundle (Production.frame P).C capture)
     (capture_1 : Nonempty P.U) {u : ℝ} {g : Shape.Hom capture (Production.Panel.Sock F)}, FQ.Projects x (Production.Panel.lot F (Program.index P.toProgram (Flyer.single P.toScenery default u 0 0) u 0)) g → Flyer.Print
     (Flyer.single P.toScenery default u 0 0) (P.item (Program.index P.toProgram (Flyer.single P.toScenery default u 0 0) u 0)).sku (Scenery.tix P.toScenery) → Flyer.span (Flyer.single P.toScenery default u 0 0)
     (Sum.inl 0) = u → Scenery.Curtained P.toScenery → Production.Panel.Tight F x (Nat.cast P.dial.n * (u - Scenery.fold P.toScenery)) (Production.Panel.spool F (Sum.inl 0) ∘ₗ g) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ qi2 _ _
      let q4 := fixed Production
      let q5 := z.toPlayhouse
      let q14 := Input.shapes (Playhouse.input q5 z.v)
      let q23 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q5.p
      let q24 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
        (Production.frame ρ.2).g) q14 q23 (Playhouse.wire q5 z.v z.r).val)
      have q25 := thePanel._proof_3 q5 z.v
      have q26 := piPresent q5 z.v
      have q27 := thePanel._proof_6 q5 z.v
      let q36 := Input.shapes (feed z)
      let q54 := fixed ℝ
      have q62 := OAI.NumberTheory.EllipticRank.Casting.Run.sock_vol._proof_1 z
      have q63 := OAI.NumberTheory.EllipticRank.Casting.Run.sock_vol._proof_4 z
      have q64 := OAI.NumberTheory.EllipticRank.Casting.Run.Voices._proof_3 z
      let q73 := Input.Map (feed z) b.R (Sock z)
      let q80 := Playhouse.cubeKey q5 u
      let q81 := Playhouse.cube q5 u
      have q82 := Advert.index._proof_2 q81 u 0 (@Playhouse.opened _ qi1 qi2)
      let q86 := (Playhouse.high q5).k
      let q87 := NF.Gal q86
      let q88 := (Playhouse.high q5).L
      let q92 := sceneOf q5.p
      let q96 := fixed StationField
      let q105 := Playhouse.Adverts q5
      have q106 := @Playhouse.opened _ qi1 qi2
      let q148 := Playhouse.here q5
      have q167 := Performance.instZeroElPad._proof_2 (Playhouse.showing q5 View.high)
      have q182 := @Tight._proof_1 z
      have q183 := @Tight._proof_4 z
      have q184 := @Tight._proof_5 z
      let q191 : (Hy ℝ) := hnatCast (Playhouse.n q5)
      let q192 := u - Playhouse.fold q5
      have q193 := @hnatCast._proof_1 ℝ Real.instNatCast (Playhouse.n q5)
      have q199 := @instSubHy._proof_1 ℝ Real.instSub u (Playhouse.fold q5)
      let q205 := q191 * q192
      have q207 := @Input.knobs._proof_3 (feed z) b.R (Sock z) (String z) (pull z) g
      have q254 := fun (q1 : ShelfModel.Stage) => have q252 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q5.p q2) => have q250 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), q2 (q6.run i) = q2 (q6.run i)) =>
        have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q6.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q6)) :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((Playhouse.input q5 z.v).f) _ (fun i => Production.frame (q2 (q6.run i))) (@Transfer.Prog.models_empty q6.stage) q8 :);
        have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q9 :); have q249 := (fun (q11 : Reidx q6.stage) (q12 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q6.run (q11.run i)))).g) (q13 : Rep q11.stage
        (String z).val q12) => have q247 := (fun (q15 : Reidx q11.stage) (q16 : ∀ (i : ShelfModel.Sample), q12 (q15.run i) = q12 (q15.run i)) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q6.run
        (q11.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q15) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q14 _
        ((Playhouse.wire q5 z.v z.r).val) _ (fun i => q12 (q15.run i)) q17 (@Rep.reidx _ q14 _ _ q12 q13 q15) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Panel ρ.1.2 ρ.2) _ _ q18 :); have q246 := (fun
        (q20 : Reidx q15.stage) (q21 : (i : ShelfModel.Sample) → Production.Panel (q2 (q6.run (q11.run (q15.run (q20.run i))))) (q12 (q15.run (q20.run i)))) (q22 : @Rep (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q6) q11) q15) q20) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v z.r)))) (fun (i : ShelfModel.Sample) => Production.Panel (q2 (@Reidx.run q1 q6 (@Reidx.run
        (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q15 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20 i))))) (q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q15
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20 i)))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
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
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q27) q21) =>
        have q244 := (fun (q28 : Reidx q20.stage) (q29 : ∀ (i : ShelfModel.Sample), q21 (q28.run i) = q21 (q28.run i)) => have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q15) q20) q28)) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q6.run (q11.run (q15.run (q20.run (q28.run i))))))) (@Transfer.Prog.models_empty q28.stage) q30 :);
        have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q31 :); have q243 := (fun (q33 : Reidx q28.stage) (q34 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q6.run (q11.run (q15.run (q20.run (q28.run
        (q33.run i)))))))).g) (q35 : Rep q33.stage b.R.val q34) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ ((Playhouse.showing q5 z.v).p) _ (fun i => q2 (q6.run (q11.run (q15.run (q20.run (q28.run
        (q33.run i))))))) (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q15) q20) q28) q33) :);
        have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2
        (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run i)))))))) (@Transfer.Prog.models_empty q33.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q36 _ b.R.val _ q34 q39 q35 :);
        have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q40 :); have q57 := (Rep.reidx (@Rep.reidx _ q14 _ _ _ (@Rep.reidx _ q14 _ _ _ (@Rep.reidx _ q14 _ _ q12 q13 q15) q20) q28) q33 :); have q242 := (fun
        (q42 : Reidx q33.stage) (q43 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run i))))))))).C (q34 (q42.run i))) (q44 : Rep q42.stage b.x q43) =>
        have q47 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q15) q20) q28) q33) q42 :); have q240 := (fun (q45 : Reidx q42.stage)
        (q46 : ∀ (i : ShelfModel.Sample), q43 (q45.run i) = q43 (q45.run i)) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run
        (q45.run i))))))))) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx q47 q45) :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => Nonempty ρ.2.U) _ _ q48 :); have q61 := (Rep.reidx (@Rep.reidx _ q24 _ _ _
        (@Rep.reidx _ q24 _ _ _ (@Rep.reidx _ q24 _ _ q21 q22 q28) q33) q42) q45 :); have q238 := (fun (q50 : Reidx q45.stage) (q51 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run
        (q45.run (q50.run i)))))))))).U) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run
        (q50.run i))))))))))) (@Transfer.Prog.models_empty q50.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q47 q45) q50))) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q36 _ b.R.val _ (fun i => q34 (q42.run (q45.run (q50.run i)))) q55
        (@Rep.reidx _ q36 _ _ _ (@Rep.reidx _ q36 _ _ _ (@Rep.reidx _ q36 _ _ q34 q35 q42) q45) q50) :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx q57 q42) q45) q50 :); have q59 := (Transfer.Prog.models_push _ (fun ρ =>
        Production) q4 _ q5.p _ (fun i => q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run i)))))))))) (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q47 q45) q50) :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q14 _ ((String z).val) _ (fun i => q12 (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run i)))))))) q59 q58 :);
        have q65 := (Rep.reidx q61 q50 :); have q66 := (@Transfer.Prog.models_push.{2, 1} q50.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) q24 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q14 q23 (String z).val) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) =>
        Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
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
        ⟨⟨PUnit.unit, q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run i)))))))))⟩, q12 (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run i)))))))⟩) (fun i => q21 (q28.run (q33.run (q42.run
        (q45.run (q50.run i)))))) q60 (Rep.reidx q61 q50) :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (Sock._proof_1 z) _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q36 _ ((Sock z).val) _ (fun i =>
        Production.Panel.Sock (q21 (q28.run (q33.run (q42.run (q45.run (q50.run i))))))) q56 q67 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q68 :); have q236 := (fun (q52 : ShelfModel.Sample → ℝ)
        (q53 : Rep q50.stage u q52) => have q235 := (fun (q70 : Reidx q50.stage) (q71 : (i : ShelfModel.Sample) → Shape.Hom (q34 (q42.run (q45.run (q50.run (q70.run i))))) (Production.Panel.Sock (q21 (q28.run (q33.run (q42.run (q45.run
        (q50.run (q70.run i))))))))) (q72 : Rep q70.stage g q71) => have q74 := (Rep.reidx (@Rep.reidx _ q36 _ _ _ (@Rep.reidx _ q36 _ _ _ (@Rep.reidx _ q36 _ _ q34 q35 q42) q45) q50) q70 :); have q75 := (Transfer.Prog.models_push _
        (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run i))))))))))) (@Transfer.Prog.models_empty q70.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (Rep.reidx q47 q45) q50) q70) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q36 _ b.R.val _ (fun i => q34 (q42.run (q45.run (q50.run (q70.run i))))) q75 q74 :);
        have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (Sock._proof_1 z) _ (@Transfer.Prog.models_push _ _ _ q24 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q14 q23 _ _ _ q75 (@Rep.reidx _ q14 _ _ _ q58 q70))
        (@Rep.reidx _ q24 _ _ _ q65 q70)) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) q36 _ ((Sock z).val) _ (fun i => Production.Panel.Sock (q21 (q28.run (q33.run (q42.run (q45.run (q50.run
        (q70.run i)))))))) q76 q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z b.R) _ b.x _ (fun i => q43 (q45.run (q50.run (q70.run i)))) q78 (@Rep.reidx _ _ _ b.x _
        (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x q43 q44 q45) q50) q70) :); have q84 := (fun (q83 : ShelfModel.Sample) => q51 (q70.run q83) :); have q85 := (@Transfer.Prog.models_assumeProof q70.stage ((_ : PUnit.{1}) × Production)
        (fun ρ => Nonempty ρ.2.U) _ q23 (@Playhouse.opened _ qi1 qi2) (fun i => ⟨PUnit.unit, q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run i))))))))))⟩) q84 q75 :);
        have q89 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ default _ (fun i => default) q75 (@Transfer.tr_std q70.stage Stamp default) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ u _ (fun i => q52
        (q70.run i)) q89 (Rep.reidx q53 q70) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ 0 _ (fun i => 0) q90 (@Transfer.tr_std q70.stage ℝ 0) :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q5.p) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q70.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q47 q45) q50) q70)) :); have q94 := (Transfer.Prog.models_push _ (fun ρ =>
        Scenery) (fixed Scenery) _ q92 _ (fun i => (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run i))))))))))).toScenery) (@Transfer.Prog.models_empty q70.stage) q93 :);
        have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q92) _ q94 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => StationField) q96 _ q86 _ (fun i => (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run
        (q45.run (q50.run (q70.run i))))))))))).toStationField) (@Transfer.Prog.models_empty q70.stage) q95 :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ q87 _ (fun i => Gal((q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run i))))))))))).K/ℚ)) (@Transfer.Prog.models_empty q70.stage) q98 :);
        have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q88 _ (fun i => (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run i))))))))))).L) q99
        (@Transfer.Prog.rep_readType _ _ _ _ _ q94) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => StationField) q96 _ q86 _ (fun i => (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run
        (q70.run i))))))))))).toStationField) q100 q95 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElArrMat._proof_1 q86 q87 q88) _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ =>
        Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Playhouse.Col q5) _ 0 _ (fun i => 0) q91 q102 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.card._proof_1 q5 default u 0 0) _ q103 :);
        have q107 := (@Transfer.Prog.models_push q70.stage ({ ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) (fun ρ => Flyer ρ.1.2.toScenery) q105 (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × Production) (fun ρ => Nonempty ρ.2.U)
        (Playhouse.Open q5) q23 q106) q81 (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run i))))))))))⟩, q51 (q70.run i)⟩) (fun i => Flyer.single (q2 (q6.run (q11.run
        (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run i))))))))))).toScenery default (q52 (q70.run i)) 0 0) q85 q104 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ u _ (fun i => q52
        (q70.run i)) q107 (Rep.reidx q53 q70) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ 0 _ (fun i => 0) q108 (@Transfer.tr_std q70.stage ℝ 0) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Shape
        (Production.frame ρ.2).g) q14 _ ((String z).val) _ (fun i => q12 (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run i))))))))) q75 (@Rep.reidx _ q14 _ _ _ q58 q70) :); have q111 := (Rep.reidx q65 q70 :);
        have q112 := (@Transfer.Prog.models_push.{2, 1} q70.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) q24 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Shape (Production.frame ρ.2).g) q14 q23 (String z).val) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) =>
        Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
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
        ⟨⟨PUnit.unit, q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run i))))))))))⟩, q12 (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run i))))))))⟩) (fun i => q21 (q28.run
        (q33.run (q42.run (q45.run (q50.run (q70.run i))))))) q110 (Rep.reidx q65 q70) :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ q82 _ q109 :); have q114 := (@Transfer.Prog.models_push.{2, 0} q70.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) (fun ρ => ρ.1.1.2.U) (Playhouse.Tickets q5) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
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
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q64)) q80 (fun i =>
        ⟨⟨⟨PUnit.unit, q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run i))))))))))⟩, q12 (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run i))))))))⟩, q21 (q28.run (q33.run
        (q42.run (q45.run (q50.run (q70.run i))))))⟩) (fun i => Program.index (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run i))))))))))).toProgram (Flyer.single (q2 (q6.run (q11.run (q15.run
        (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run i))))))))))).toScenery default (q52 (q70.run i)) 0 0) (q52 (q70.run i)) 0) q112 (Transfer.Prog.rep_read _ _ _ _ _ q82 _ q109) :);
        have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (lot._proof_1 z q80) _ q114 :); have q116 := (@Transfer.Prog.models_push q70.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape
        (Production.frame ρ.1.2).g) × Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (fun ρ => Bundle (Production.frame ρ.1.1.1.2).C ρ.1.2) (Pool z (Sock z)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z b.R) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ =>
        Shape (Production.frame ρ.1.2).g) q36 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q36 q23 b.R.val) (Sock z).val) b.x) (Run.lot z q80) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q11.run
        (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run i))))))))))⟩, q34 (q42.run (q45.run (q50.run (q70.run i))))⟩, Production.Panel.Sock (q21 (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run i)))))))⟩, q43
        (q45.run (q50.run (q70.run i)))⟩) (fun i => Production.Panel.lot (q21 (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run i))))))) (Program.index (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run
        (q70.run i))))))))))).toProgram (Flyer.single (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run i))))))))))).toScenery default (q52 (q70.run i)) 0 0) (q52 (q70.run i)) 0)) q79 q115 :);
        have q117 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q73 _ g _ q71 q116 q72 :); have q118 := (Transfer.Prog.tr_readProp _ (fun ρ => FQ.Projects ρ.1.1.2 ρ.1.2 ρ.2) _ _ q117 :); have q234 := (fun
        (q119 : Reidx q70.stage) (q120 : ∀ (i : ShelfModel.Sample), FQ.Projects (q43 (q45.run (q50.run (q70.run (q119.run i))))) (Production.Panel.lot (q21 (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run i))))))))
        (Program.index (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run i)))))))))))).toProgram (Flyer.single (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run
        (q50.run (q70.run (q119.run i)))))))))))).toScenery default (q52 (q70.run (q119.run i))) 0 0) (q52 (q70.run (q119.run i))) 0)) (q71 (q119.run i))) => have q121 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _
        (fun i => q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run i)))))))))))) (@Transfer.Prog.models_empty q119.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (Rep.reidx q47 q45) q50) q70) q119) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ default _ (fun i => default) q121 (@Transfer.tr_std q119.stage Stamp default) :);
        have q123 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ u _ (fun i => q52 (q70.run (q119.run i))) q122 (Rep.reidx (Rep.reidx q53 q70) q119) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ 0 _ (fun i => 0) q123
        (@Transfer.tr_std q119.stage ℝ 0) :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run
        (q119.run i)))))))))))) (@Transfer.Prog.models_empty q119.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q47 q45) q50) q70) q119) :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _
        (sceneOf._proof_1 q5.p) _ q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q92 _ (fun i => (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run
        (q119.run i)))))))))))).toScenery) (@Transfer.Prog.models_empty q119.stage) q126 :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q92) _ q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q96 _ q86 _ (fun i => (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run i)))))))))))).toStationField) (@Transfer.Prog.models_empty q119.stage) q128 :);
        have q130 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q87 _ (fun i => Gal((q2 (q6.run (q11.run (q15.run (q20.run
        (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run i)))))))))))).K/ℚ)) (@Transfer.Prog.models_empty q119.stage) q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q88 _
        (fun i => (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run i)))))))))))).L) q131 (@Transfer.Prog.rep_readType _ _ _ _ _ q127) :); have q133 := (Transfer.Prog.models_push _
        (fun ρ => StationField) q96 _ q86 _ (fun i => (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run i)))))))))))).toStationField) q132 q128 :);
        have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElArrMat._proof_1 q86 q87 q88) _ q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K)
        (Playhouse.Col q5) _ 0 _ (fun i => 0) q124 q134 :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.card._proof_1 q5 default u 0 0) _ q135 :); have q137 := (@Transfer.Prog.models_push q119.stage
        ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q105 q23 q81 (fun i => ⟨PUnit.unit, q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run i)))))))))))⟩) (fun i =>
        Flyer.single (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run i)))))))))))).toScenery default (q52 (q70.run (q119.run i))) 0 0) q121 q136 :); have q139 := (fun
        (q138 : ShelfModel.Sample) => q51 (q70.run (q119.run q138)) :); have q140 := (@Transfer.Prog.models_assumeProof q119.stage ((_ : PUnit.{1}) × Production) (fun ρ => Nonempty ρ.2.U) _ q23 q106 (fun i => ⟨PUnit.unit, q2 (q6.run
        (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run i)))))))))))⟩) q139 q121 :); have q141 := (@Transfer.Prog.models_push q119.stage ({ ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U })
        (fun ρ => Flyer ρ.1.2.toScenery) q105 (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × Production) (fun ρ => Nonempty ρ.2.U) (Playhouse.Open q5) q23 q106) q81 (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q11.run (q15.run (q20.run (q28.run
        (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run i)))))))))))⟩, q51 (q70.run (q119.run i))⟩) (fun i => Flyer.single (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run
        (q119.run i)))))))))))).toScenery default (q52 (q70.run (q119.run i))) 0 0) q140 q136 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ u _ (fun i => q52 (q70.run (q119.run i))) q141 (Rep.reidx
        (Rep.reidx q53 q70) q119) :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ 0 _ (fun i => 0) q142 (@Transfer.tr_std q119.stage ℝ 0) :); have q144 := (@Transfer.Prog.models_push q119.stage
        ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => ρ.1.2.U) (Playhouse.Tickets q5) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q105 q23 q81) q80 (fun i => ⟨⟨PUnit.unit, q2
        (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run i)))))))))))⟩, Flyer.single (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run
        (q119.run i)))))))))))).toScenery default (q52 (q70.run (q119.run i))) 0 0⟩) (fun i => Program.index (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run i)))))))))))).toProgram
        (Flyer.single (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run i)))))))))))).toScenery default (q52 (q70.run (q119.run i))) 0 0) (q52 (q70.run (q119.run i))) 0) q137
        (Transfer.Prog.rep_read _ _ _ _ _ q82 _ q143) :); have q145 := (Transfer.Prog.tr_readProp _ (fun ρ => Flyer.Print ρ.1.2 (ρ.1.1.2.item ρ.2).sku (Scenery.tix ρ.1.1.2.toScenery)) _ _ q144 :); have q188 := (Rep.reidx
        (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x q43 q44 q45) q50) q70) q119 :); have q233 := (fun (q146 : Reidx q119.stage) (q147 : ∀ (i : ShelfModel.Sample), Flyer.Print (Flyer.single (q2 (q6.run (q11.run
        (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run i))))))))))))).toScenery default (q52 (q70.run (q119.run (q146.run i)))) 0 0) ((q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run
        (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run i))))))))))))).item (Program.index (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run i))))))))))))).toProgram
        (Flyer.single (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run i))))))))))))).toScenery default (q52 (q70.run (q119.run (q146.run i)))) 0 0) (q52 (q70.run (q119.run
        (q146.run i)))) 0)).sku (Scenery.tix (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run i))))))))))))).toScenery)) => have q149 := (Rep.reidx (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q47 q45) q50) q70) q119) q146 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run
        (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run i))))))))))))) (@Transfer.Prog.models_empty q146.stage) q149 :); have q151 := (Rep.reidx (Rep.reidx (Rep.reidx q53 q70) q119) q146 :); have q152 := (Transfer.Prog.models_push _
        (fun ρ => Stamp) (fixed Stamp) _ default _ (fun i => default) q150 (@Transfer.tr_std q146.stage Stamp default) :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ u _ (fun i => q52 (q70.run (q119.run
        (q146.run i)))) q152 q151 :); have q154 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ 0 _ (fun i => 0) q153 (@Transfer.tr_std q146.stage ℝ 0) :); have q155 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q92) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q92 _ _ (@Transfer.Prog.models_empty q146.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 q5.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q146.stage) q149))) :); have q156 := (Transfer.Prog.models_push _ (fun ρ => StationField) q96 _ q86 _ (fun i => (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run
        (q70.run (q119.run (q146.run i))))))))))))).toStationField) (@Transfer.Prog.models_empty q146.stage) q155 :); have q157 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q156 :); have q158 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q87 _ (fun i => Gal((q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run i))))))))))))).K/ℚ))
        (@Transfer.Prog.models_empty q146.stage) q157 :); have q159 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q92 _ (fun i => (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run
        (q70.run (q119.run (q146.run i))))))))))))).toScenery) (@Transfer.Prog.models_empty q146.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 q5.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q146.stage) q149)) :); have q160 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q159 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q88 _ (fun i => (q2
        (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run i))))))))))))).L) q158 q160 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => StationField) q96 _ q86 _ (fun i => (q2
        (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run i))))))))))))).toStationField) q161 q155 :); have q163 := (Transfer.Prog.rep_read _ _ _ _ _
        (NF.instZeroElArrMat._proof_1 q86 q87 q88) _ q162 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Playhouse.Col q5) _ 0 _ (fun i => 0) q154 q163 :);
        have q165 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.card._proof_1 q5 default u 0 0) _ q164 :); have q166 := (@Transfer.Prog.models_push q146.stage ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q105 q23 q81
        (fun i => ⟨PUnit.unit, q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run i))))))))))))⟩) (fun i => Flyer.single (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run
        (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run i))))))))))))).toScenery default (q52 (q70.run (q119.run (q146.run i)))) 0 0) q150 q165 :); have q168 := (Transfer.Prog.rep_read _ _ _ _ _ q167 _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q146.stage) q149) :); have q169 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Pad ρ.2.toScenery) (Playhouse.Pod q5) _ 0 _ (fun i => 0) q150 q168 :);
        have q170 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.stepIn._proof_1 q5 0) _ q169 :); have q171 := (@Transfer.Prog.models_push q146.stage ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ =>
        Scenery.Path ρ.1.2.toScenery) (Playhouse.Path q5) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q105 q23 q81) q148 (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run
        (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run i))))))))))))⟩, Flyer.single (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run i))))))))))))).toScenery default
        (q52 (q70.run (q119.run (q146.run i)))) 0 0⟩) (fun i => Sum.inl 0) q166 q170 :); have q172 := (Transfer.Prog.rep_read _ _ _ _ _ (@Advert.width._proof_1 q5 q81 q148) _ q171 :); have q173 := (Transfer.tr_eq _ _
        (Advert.width q81 q148) _ _ _ q172 q151 :); have q232 := (fun (q174 : Reidx q146.stage) (q175 : ∀ (i : ShelfModel.Sample), Flyer.span (Flyer.single (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run
        (q70.run (q119.run (q146.run (q174.run i)))))))))))))).toScenery default (q52 (q70.run (q119.run (q146.run (q174.run i))))) 0 0) (Sum.inl 0) = q52 (q70.run (q119.run (q146.run (q174.run i))))) => have q178 := (Rep.reidx
        (@Rep.reidx _ q14 _ _ _ (@Rep.reidx _ q14 _ _ _ (@Rep.reidx _ q14 _ _ _ q58 q70) q119) q146) q174 :); have q230 := (fun (q176 : Reidx q174.stage) (q177 : ∀ (i : ShelfModel.Sample), Scenery.Curtained (q2 (q6.run (q11.run (q15.run
        (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run (q176.run i))))))))))))))).toScenery) => have q179 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q6.run
        (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run (q176.run i))))))))))))))) (@Transfer.Prog.models_empty q176.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q149 q174) q176) :); have q180 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q14 _ ((String z).val) _ (fun i => q12 (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run
        (q70.run (q119.run (q146.run (q174.run (q176.run i))))))))))))) q179 (Rep.reidx q178 q176) :); have q181 := (Rep.reidx (@Rep.reidx _ q24 _ _ _ (@Rep.reidx _ q24 _ _ _ (@Rep.reidx _ q24 _ _ _ q111 q119) q146) q174) q176 :);
        have q185 := (@Transfer.Prog.models_push.{2, 1} q176.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) q24 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Shape (Production.frame ρ.2).g) q14 q23 (String z).val) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) =>
        Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q182) fun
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
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q183) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q184) (fun i =>
        ⟨⟨PUnit.unit, q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run (q176.run i))))))))))))))⟩, q12 (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run
        (q70.run (q119.run (q146.run (q174.run (q176.run i))))))))))))⟩) (fun i => q21 (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run (q176.run i))))))))))) q180 q181 :); have q186 := (Rep.reidx
        (@Rep.reidx _ q36 _ _ _ (@Rep.reidx _ q36 _ _ _ (@Rep.reidx _ q36 _ _ _ q74 q119) q146) q174) q176 :); have q187 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.2).g) q36 _ b.R.val _ (fun i => q34 (q42.run
        (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run (q176.run i))))))))) q185 q186 :); have q189 := (Rep.reidx (Rep.reidx (Rep.reidx q188 q146) q174) q176 :); have q190 := (Transfer.Prog.models_push _ (fun ρ => Bundle
        (Production.frame ρ.1.1.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q43 (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run (q176.run i)))))))) q187 q189 :); have q194 := (Transfer.Prog.rep_read _ _ _ _ _
        (sceneOf._proof_1 q5.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q176.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q149 q174) q176)) :); have q195 := (Transfer.Prog.models_push _
        (fun ρ => Scenery) (fixed Scenery) _ q92 _ (fun i => (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run (q176.run i))))))))))))))).toScenery)
        (@Transfer.Prog.models_empty q176.stage) q194 :); have q196 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q92) _ q195 :); have q197 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Playhouse.n q5) _ (fun i => (q2
        (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run (q176.run i))))))))))))))).dial.n) (@Transfer.Prog.models_empty q176.stage) q196 :);
        have q198 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ q191 _ (fun i => Nat.cast (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run
        (q176.run i))))))))))))))).dial.n) (@Transfer.Prog.models_empty q176.stage) (Transfer.Prog.rep_read _ _ _ _ _ q193 _ q197) :); have q200 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.fold._proof_1 q5) _ q179 :);
        have q201 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ u _ (fun i => q52 (q70.run (q119.run (q146.run (q174.run (q176.run i)))))) (@Transfer.Prog.models_empty q176.stage) (@Rep.reidx _ q54 _ u _
        (@Rep.reidx _ q54 _ u _ q151 q174) q176) :); have q202 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ (Playhouse.fold q5) _ (fun i => Scenery.fold (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run
        (q50.run (q70.run (q119.run (q146.run (q174.run (q176.run i))))))))))))))).toScenery) q201 q200 :); have q203 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ q192 _ (fun i => q52 (q70.run (q119.run (q146.run (q174.run
        (q176.run i))))) - Scenery.fold (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run (q176.run i))))))))))))))).toScenery) q198
        (Transfer.Prog.rep_read _ _ _ _ _ q199 _ q202) :); have q204 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q191 q192) _ q203 :); have q206 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q54 _ q205 _
        (fun i => Nat.cast (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run (q176.run i))))))))))))))).dial.n * (q52 (q70.run (q119.run (q146.run (q174.run
        (q176.run i))))) - Scenery.fold (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run (q176.run i))))))))))))))).toScenery)) q190 q204 :);
        have q208 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q176.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q149 q174) q176)) :); have q209 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run
        (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run (q176.run i)))))))))))))))) (@Transfer.Prog.models_empty q176.stage) q208 :); have q210 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q36 _ b.R.val _ (fun i => q34
        (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run (q176.run i))))))))) q209 q186 :); have q211 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q36 _ ((Sock z).val) _ (fun i => Production.Panel.Sock (q21
        (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run (q176.run i)))))))))))) q210 (@Transfer.Prog.rep_read _ _ _ _ _ q36 (Sock._proof_1 z) _
        (@Transfer.Prog.models_push _ _ _ q24 _ _ _ _ q180 q181)) :); have q212 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q36 _ ((String z).val) _ (fun i => q12 (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run
        (q70.run (q119.run (q146.run (q174.run (q176.run i))))))))))))) q211 (Rep.reidx q178 q176) :); have q213 := (Transfer.Prog.rep_read _ _ _ _ _ q167 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q176.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q149 q174) q176)) :); have q214 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Pad ρ.2.toScenery) (Playhouse.Pod q5) _ 0 _ (fun i =>
        0) q179 q213 :); have q215 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.stepIn._proof_1 q5 0) _ q214 :); have q216 := (@Transfer.Prog.models_push.{2, 1} q176.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) q24 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q14 q23 (String z).val) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El
        (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q62) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun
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
        (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q63) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val
        (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q64) (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run (q176.run i))))))))))))))⟩, q12
        (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run (q176.run i))))))))))))⟩) (fun i => q21 (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run
        (q176.run i))))))))))) q180 q181 :); have q217 := ((by with_unfolding_all exact @Transfer.Prog.models_push.{2, 0} q176.stage ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2)
                                                                                    (fun ρ => Scenery.Path ρ.1.1.2.toScenery) (Playhouse.Path q5) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                                                                    (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                                    Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2)
                                                                                    (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
                                                                                    (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                                    Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun
                                                                                    (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
                                                                                    (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
                                                                                    (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active
                                                                                    (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v z.r)))) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
                                                                                    (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
                                                                                    (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
                                                                                    (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active
                                                                                    (Playhouse.input z.toPlayhouse z.v) a) (String z))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
                                                                                    (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma
                                                                                    (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) =>
                                                                                    Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                                    Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                                                                    Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read
                                                                                    (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2
                                                                                    (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun
                                                                                    (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                                    Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                                                                    (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) =>
                                                                                    Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                                    Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                                                                    Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El
                                                                                    (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
                                                                                    (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q62) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                                    Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                                                                    (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
                                                                                    (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                                    Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq
                                                                                    (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
                                                                                    (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                                                                    (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                                                                    (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
                                                                                    (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                                    Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq
                                                                                    (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
                                                                                    (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                                    Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                                                                    (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
                                                                                    (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                                    Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq
                                                                                    (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
                                                                                    (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery)
                                                                                    (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape
                                                                                    (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
                                                                                    (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) =>
                                                                                    Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2
                                                                                    (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                                                                                    (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                                    Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                                                                    (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                                                                    (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape
                                                                                    (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
                                                                                    Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
                                                                                    (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                                    Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
                                                                                    (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                                    Nat) => Production) => Shape (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g
                                                                                    (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma
                                                                                    (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                                                                    (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes
                                                                                    (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                                    Nat) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat
                                                                                    (nat_lit 12) (instOfNatNat (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El
                                                                                    (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))))
                                                                                    (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun
                                                                                    (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
                                                                                    (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun
                                                                                    (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
                                                                                    (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes
                                                                                    (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active
                                                                                    (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q63) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
                                                                                    (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma
                                                                                    (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) =>
                                                                                    Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                                    Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                                                                    Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El
                                                                                    (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
                                                                                    (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q64)) q148 (fun i => ⟨⟨⟨PUnit.unit, q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run
                                                                                    (q50.run (q70.run (q119.run (q146.run (q174.run (q176.run i))))))))))))))⟩, q12 (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run
                                                                                    (q119.run (q146.run (q174.run (q176.run i))))))))))))⟩, q21 (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run
                                                                                    (q176.run i))))))))))⟩) (fun i => Sum.inl 0) q216 q215 : (@Transfer.Prog.Models (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119) q146) q174) q176) (@Sigma (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) => Scenery.Path ρ.1.1.2.toScenery) (Transfer.Prog.push (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) =>
        Production.Panel ρ.1.2 ρ.2) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) => Scenery.Path ρ.1.1.2.toScenery)
        (Playhouse.Path z.toPlayhouse) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.readType (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p)
        (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v z.r)))) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes
        (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun
        (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (String z))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p)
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
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q64)) (Playhouse.here z.toPlayhouse)) fun (i : ShelfModel.Sample) => @Sigma.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) => Scenery.Path ρ.1.1.2.toScenery)
        (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Production) PUnit.unit (q2 (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q6) q11) q15 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119) q146 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119) q146) q174 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119) q146) q174) q176 i)))))))))))))))) (q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q15
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119) q146 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119) q146) q174 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119) q146) q174) q176 i)))))))))))))) (q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q6) q11) q15) q20) q28 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119) q146 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119) q146) q174 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119) q146) q174) q176 i)))))))))))) (@Sum.inl (Scenery.Pad (q2 (@Reidx.run q1 q6
        (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q15 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q6) q11) q15) q20) q28 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119) q146 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119) q146) q174 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119) q146) q174) q176 i))))))))))))))).toScenery) (Scenery.Pad (q2
        (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q15 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119) q146 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119) q146) q174 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119) q146) q174) q176 i))))))))))))))).toScenery) (@OfNat.ofNat
        (Scenery.Pad (q2 (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q15 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119) q146 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119) q146) q174 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119) q146) q174) q176 i))))))))))))))).toScenery) (nat_lit 0) (@Fin.instOfNat (q2 (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q6) q11) q15 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119) q146 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119) q146) q174 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119) q146) q174) q176 i))))))))))))))).pad (Performance.instZeroElPad._proof_1 (@Sigma.mk PUnit.{1} (fun
        (ρ : PUnit.{1}) => Production) PUnit.unit (q2 (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q15 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119) q146 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119) q146) q174 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q6) q11) q15) q20) q28) q33) q42) q45) q50) q70) q119) q146) q174) q176 i))))))))))))))))) (nat_lit 0)))))) :); have q218 := (Transfer.Prog.rep_read _ _ _ _ _ (spool._proof_1 z q148) _ q217 :);
        have q219 := (@Transfer.Prog.models_push q176.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map (feed z) (Sock z) (String z))
        (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q36 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q36
        (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q36 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (feed z).f) b.R.val) (Sock z).val) (String z).val) (pull z) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run (q176.run i)))))))))))))))⟩, q34 (q42.run (q45.run (q50.run (q70.run
        (q119.run (q146.run (q174.run (q176.run i))))))))⟩, Production.Panel.Sock (q21 (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run (q176.run i)))))))))))⟩, q12 (q15.run (q20.run (q28.run (q33.run
        (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run (q176.run i))))))))))))⟩) (fun i => Production.Panel.spool (q21 (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run
        (q176.run i))))))))))) (Sum.inl 0)) q212 q218 :); have q220 := (Rep.reidx (@Rep.reidx _ q73 _ g _ (@Rep.reidx _ q73 _ g _ (@Rep.reidx _ q73 _ g q71 q72 q119) q146) q174) q176 :); have q221 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q73 _ g _ (fun i => q71 (q119.run (q146.run (q174.run (q176.run i))))) q219 q220 :); have q222 := (Transfer.Prog.rep_read _ _ _ _ _ q207 _ q221 :);
        have q223 := (@Transfer.Prog.models_push.{2, 0} q176.stage ((_ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) × Shape (Production.frame ρ.1.1.2).g) × Bundle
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
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q182) fun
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
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q183) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q184))
        (@Subtype.val (NSA.Obj.El (Input.shapes (feed z))) (fun (a : NSA.Obj.El (Input.shapes (feed z))) => Input.Active (feed z) a) (@R z b))) (@x z b)) (@HMul.hMul (Hy Real) (NSA.Obj.El (fixed Real)) (Hy Real) (@instHMul (Hy Real)
        (@instMulHy Real Real.instMul)) (@hnatCast Real Real.instNatCast (Playhouse.n z.toPlayhouse)) (@HSub.hSub (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (NSA.Obj.El (fixed Real)) (@instHSub (NSA.Obj.El (fixed Real))
        (@instSubHy Real Real.instSub)) u (Playhouse.fold z.toPlayhouse)))) (Knobs.Arr.comp (pull z) g) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run
        (q146.run (q174.run (q176.run i))))))))))))))⟩, q12 (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run (q176.run i))))))))))))⟩, q21 (q28.run (q33.run (q42.run (q45.run (q50.run
        (q70.run (q119.run (q146.run (q174.run (q176.run i))))))))))⟩, q34 (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run (q176.run i))))))))⟩, q43 (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run
        (q176.run i)))))))⟩, Nat.cast (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run (q176.run i))))))))))))))).dial.n * (q52 (q70.run (q119.run (q146.run (q174.run
        (q176.run i))))) - Scenery.fold (q2 (q6.run (q11.run (q15.run (q20.run (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run (q176.run i))))))))))))))).toScenery)⟩) (fun i => Production.Panel.spool (q21
        (q28.run (q33.run (q42.run (q45.run (q50.run (q70.run (q119.run (q146.run (q174.run (q176.run i))))))))))) (Sum.inl 0) ∘ₗ q71 (q119.run (q146.run (q174.run (q176.run i))))) q206 (Transfer.Prog.rep_read _ _ _ _ _ q207 _ q221) :);
        have q224 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Panel.Tight ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q223 :); have q228 := (fun (q225 : ShelfModel.Sample) => have q226 := (q51 (q70.run (q119.run (q146.run (q174.run
        (q176.run q225))))) :); (q0 _ _ _ _ _ q226 (q120 (q146.run (q174.run (q176.run q225)))) (q147 (q174.run (q176.run q225))) (q175 (q176.run q225)) (q177 q225) :) :); have q229 := (Transfer.finish (Tight b q205 (Knobs.Arr.comp
        (pull z) g)) _ q224 q228 :); (Transfer.doneBase q176.stage _ q229 :) :); (Transfer.dischargeProof _ _ _ c _ (@Transfer.Prog.tr_readProp _ _ _ q23 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ q149 q174))) q230 :) :); (Transfer.dischargeProof _ _ _ e _ q173 q232 :) :); (Transfer.dischargeProof _ _ _ h _ q145 q233 :) :);
        (Transfer.dischargeProof _ _ _ pr _ q118 q234 :) :); (Transfer.discharge _ _ q73 _ _ q69 q235 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50.stage Type ℝ) q236 :) :); (Transfer.dischargeProof _ _ _ (id
        (@Playhouse.opened _ qi1 qi2)) _ q49 q238 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q43 q43 q44 q44) q240 :) :); (Transfer.discharge _ _ (Pool z b.R) _ _ q41 q242 :) :);
        (Transfer.discharge _ _ q36 _ _ q32 q243 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q21 q21 q22 q22) q244 :) :); (Transfer.discharge _ _ _ _ _ q19 q246 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ q14 _ _ _ q12 q12 q13 q13) q247 :) :); (Transfer.discharge _ _ q14 _ _ q10 q249 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q250 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q252 :)
      exact Transfer.doneClose _ _ q254); clear u g hu reach pr wash w h e c; intro P S F capture x capture u g pr h e c)
  simpa only [e] using! (F.released_blend pr h c (.inl 0)).range

end Bench

/-- Detection at a stamp. -/
lemma detect {t} {a : z.Note} (spot : z.Spot t)
    (ha : a ∈ₕ z.axis t.mu)
    (quiet : ∀ᶠ b : z.Bench in atTop, b.echo t a = 0) : a = 0 := by
  have hx := z.size_mu spot
  obtain ⟨b,⟨g,pr,rfl⟩,q⟩ := ((z.axis_read ha).and quiet).exists
  rw [b.echo_spec _ (b.mild (b.short_cube hx pr)), b.paint_zero, b.soaked_iff] at q
  apply b.kill_cube hx (s := fun _ : fixed Unit => t) (by exact fun I => plot_fun fun J r x a => legal_auto t J) (fun _ => spot) _ _ pr
  · exact q.mono (fun _ h _ => h)
  · (suffices qqq0 : ∀ {t : Stamp} (i j : Unit), ¬i = j → t.b ≤ t.a ∨ t.b ≤ t.a from (by
        set_option backward.isDefEq.respectTransparency false in
        have qq31 := fun (qq1 : ShelfModel.Stage) => have qq29 := (fun (qq2 : ShelfModel.Sample → Stamp) (qq3 : Rep qq1 t qq2) => have qq24 := (fun (qq4 : NSA.Obj.El (fixed Unit)) (qq5 : Reidx qq1) (qq6 : ShelfModel.Sample → Unit)
          (qq7 : Rep qq5.stage qq4 qq6) => have qq22 := (fun (qq8 : NSA.Obj.El (fixed Unit)) (qq9 : Reidx qq5.stage) (qq10 : ShelfModel.Sample → Unit) (qq11 : Rep qq9.stage qq8 qq10) => have qq12 := (Transfer.tr_eq _ _ _ _ _ _
          (Rep.reidx qq7 qq9) qq11 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ t _ (fun i => qq2 (qq5.run (qq9.run i))) (@Transfer.Prog.models_empty qq9.stage) (Rep.reidx (Rep.reidx qq3 qq5) qq9) :);
          have qq14 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 t) _ qq13 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I t) _ (fun i => (qq2 (qq5.run (qq9.run i))).toBand)
          (@Transfer.Prog.models_empty qq9.stage) qq14 :); have qq16 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I t)) _ qq15 :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HB.b (Slot.I t)) _ (fun i =>
          (qq2 (qq5.run (qq9.run i))).b) (@Transfer.Prog.models_empty qq9.stage) qq16 :); have qq18 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I t)) _ qq15 :); have qq19 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ (HB.a (Slot.I t)) _ (fun i => (qq2 (qq5.run (qq9.run i))).a) qq17 qq18 :); have qq20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq19 :); (Transfer.tr_arrow _ (Slot.Apart t t) _ _
          (Transfer.tr_not _ _ qq12) (Transfer.tr_or _ _ _ _ qq20 qq20) :) :); (Transfer.tr_all _ _ (fun j => qq4 ≠ j → Slot.Apart t t) (fun i j => ¬qq6 i = j → (qq2 (qq5.run i)).b ≤ (qq2 (qq5.run i)).a ∨ (qq2 (qq5.run i)).b ≤ (qq2
          (qq5.run i)).a) (@Transfer.tr_std qq5.stage Type Unit) qq22 :) :); have qq25 := (Transfer.tr_all _ _ (fun i => ∀ (j : NSA.Obj.El (fixed Unit)), i ≠ j → Slot.Apart t t) (fun i i_1 =>
          ∀ (j : Unit), ¬i_1 = j → (qq2 i).b ≤ (qq2 i).a ∨ (qq2 i).b ≤ (qq2 i).a) (@Transfer.tr_std qq1 Type Unit) qq24 :); have qq27 := (fun (qq26 : ShelfModel.Sample) => @qqq0 (qq2 qq26) :); (Transfer.doneBase qq1 _
          (Transfer.finish _ _ qq25 qq27) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type Stamp) qq29 :)
        exact Transfer.doneClose _ _ qq31); clear t spot hx pr ha quiet q; intro t); simp
  · (suffices qqq0 : ∀ {x22 : Stamp}, ∀ (capture : Finite Unit), @LE.le ℝ _ (x22.t * Band.ell x22.toBand) (@FMeasure.eval Unit (@FMeasure.count Unit (@Finset.univ Unit (@Fintype.ofFinite Unit (HFinset.univ._proof_1
       ⟨⟨PUnit.unit, Unit⟩, capture⟩)))) (fun i => x22.t * Band.ell x22.toBand)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have qq4 := @instHFiniteFixedOfFinite _ (@Finite.of_fintype Unit PUnit.fintype)
        let qq5 := fixed Unit
        have qq9 := @instMulHy._proof_1 ℝ Real.instMul (Slot.t t) (Slot.ell t)
        let qq18 := HMeasure.count (HFinset.univ qq5)
        let qq19 := opackOn (HFinset.pred (HMeasure.supp qq18)) fun i => Slot.mu t
        have qq47 := fun (qq1 : ShelfModel.Stage) => have qq6 := (Transfer.tr_fact (IsHFinite qq5) _ (@Transfer.Prog.tr_readProp qq1 _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq1)
          (@Transfer.tr_std qq1 Type Unit))) :); have qq45 := (fun (qq2 : ShelfModel.Sample → Stamp) (qq3 : Rep qq1 t qq2) => have qq43 := (fun (qq7 : Reidx qq1) (qq8 : ∀ (i : ShelfModel.Sample), Finite Unit) =>
          have qq10 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ t _ (fun i => qq2 (qq7.run i)) (@Transfer.Prog.models_empty qq7.stage) (Rep.reidx qq3 qq7) :); have qq11 := (Transfer.Prog.rep_read _ _ _ _ _
          (Slot.t._proof_1 t) _ qq10 :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.t t) _ (fun i => (qq2 (qq7.run i)).t) (@Transfer.Prog.models_empty qq7.stage) qq11 :);
          have qq13 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 t) _ qq10 :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I t) _ (fun i => (qq2 (qq7.run i)).toBand)
          (@Transfer.Prog.models_empty qq7.stage) qq13 :); have qq15 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (Slot.I t)) _ qq14 :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.ell t) _ (fun i =>
          Band.ell (qq2 (qq7.run i)).toBand) qq12 qq15 :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.mu t) _ (fun i => (qq2 (qq7.run i)).t * Band.ell (qq2 (qq7.run i)).toBand)
          (@Transfer.Prog.models_empty qq7.stage) (Transfer.Prog.rep_read _ _ _ _ _ qq9 _ qq16) :); have qq20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ qq5 _ (fun i => Unit)
          (@Transfer.Prog.models_empty qq7.stage) (@Transfer.tr_std qq7.stage Type Unit) :); have qq21 := (@Transfer.Prog.models_assumeProof qq7.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) (GermKit.U.standard Type) Transfer.Prog.empty qq5) qq4 (fun i => ⟨PUnit.unit, Unit⟩) qq8 qq20 :); have qq22 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ qq4) _ qq21 :);
          have qq23 := (@Transfer.Prog.models_push qq7.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset qq5) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty qq5) (HFinset.univ qq5)
          (fun i => ⟨PUnit.unit, Unit⟩) (fun (i : ShelfModel.Sample) => @Finset.univ Unit (Fintype.ofFinite Unit)) qq20 qq22 :); have qq24 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 qq5 (HFinset.univ qq5)) _ qq23 :);
          have qq25 := (@Transfer.Prog.models_push qq7.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure qq5) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty qq5) qq18 (fun i =>
          ⟨PUnit.unit, Unit⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count Unit (@Finset.univ Unit (Fintype.ofFinite Unit))) qq20 qq24 :); have qq34 := (fun (qq26 : NSA.Obj.El qq5) (qq27 : Reidx qq7.stage)
          (qq28 : ShelfModel.Sample → Unit) (qq29 : Rep qq27.stage qq26 qq28) => have qq30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.t t) _ (fun i => (qq2 (qq7.run (qq27.run i))).t)
          (@Transfer.Prog.models_empty qq27.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Slot.t._proof_1 t) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ t _ _ (@Transfer.Prog.models_empty qq27.stage) (@Rep.reidx _ _ _ t _
          (Rep.reidx qq3 qq7) qq27))) :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I t) _ (fun i => (qq2 (qq7.run (qq27.run i))).toBand) (@Transfer.Prog.models_empty qq27.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ _ (Slot.I._proof_1 t) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ t _ _ (@Transfer.Prog.models_empty qq27.stage) (@Rep.reidx _ _ _ t _ (Rep.reidx qq3 qq7) qq27))) :);
          have qq32 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (Slot.I t)) _ qq31 :); have qq33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.ell t) _ (fun i => Band.ell (qq2 (qq7.run
          (qq27.run i))).toBand) qq30 qq32 :); (Transfer.Prog.rep_read _ _ _ _ _ qq9 _ qq33 :) :); have qq35 := (opackOn_rep _ _ (fun i => Slot.mu t) _ _ (fun i i_1 => (qq2 (qq7.run i)).t * Band.ell (qq2 (qq7.run i)).toBand)
          (@Transfer.tr_std qq7.stage Type Unit) (@Transfer.tr_std qq7.stage Type ℝ) qq34 (HFinset.pred (HMeasure.supp qq18)) :); have qq36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr qq5 (fixed ℝ)) _ qq19 _ (fun i i_1 => (qq2
          (qq7.run i)).t * Band.ell (qq2 (qq7.run i)).toBand) qq25 qq35 :); have qq37 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 qq5 qq18 qq19) _ qq36 :); have qq38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (hsum fun (i : NSA.Obj.El qq5) => Slot.mu t) _ (fun (i : ShelfModel.Sample) => @FMeasure.eval Unit (@FMeasure.count Unit (@Finset.univ Unit (Fintype.ofFinite Unit))) (fun i_1 => (qq2 (qq7.run i)).t * Band.ell (qq2
          (qq7.run i)).toBand)) qq17 qq37 :); have qq39 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq38 :); have qq41 := (fun (qq40 : ShelfModel.Sample) => @qqq0 (qq2 (qq7.run qq40)) (qq8 qq40) :);
          (Transfer.doneBase qq7.stage _ (Transfer.finish _ _ qq39 qq41) :) :); (Transfer.dischargeProof _ _ _ (id qq4) _ qq6 qq43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type Stamp) qq45 :)
        exact Transfer.doneClose _ _ qq47); clear t spot hx pr ha quiet q; intro t capture); simp

/-- Equality of pins in the critical axis can be checked by checking their `echo`s
 on sufficiently high benches. -/
lemma detect_eq {t} {a a' : z.Note} (spot : z.Spot t)
    (ha : a ∈ₕ z.axis t.mu) (ha' : a' ∈ₕ z.axis t.mu)
    (quiet : ∀ᶠ b : z.Bench in atTop, b.echo t a = b.echo t a') : a = a' := by
  apply sub_eq_zero.mp
  apply z.detect spot (Zone.sub_mem _ ha ha')
  filter_upwards [quiet,z.axis_diff t (z.size_mu spot) ha ha'] with b e h
  exact h.trans (sub_eq_zero.mpr e)
