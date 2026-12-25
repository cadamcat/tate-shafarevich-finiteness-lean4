-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.Width

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

open scoped CastFees
namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)
  {s t : Slot} {x y : ℝˢ} {p : HPrime} {M N : Swatch}

theorem Ticket.rent_diameter {z : Station} {i j : ℕˢ}
    (a : z.Ticket s x i) (b : z.Ticket s y j) :
    (a.rent : ℝˢ) - b.rent ≤ₐ[z.r.v] z.tax s := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toParams
   let q3 := q2.toSettings
   let q4 := Scale.v q3.r
   let q5 := q3.G
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Scale.v q5
   let q10 := q2.K0
   let q11 := q10 * Slot.self s
   let q12 := Tropic.Step.one q8
   let q14 := Scale.R.val (Scale.res q5 q11)
   let q15 := q11 - q14
   have q16 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.h) q9 q12) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
   have q17 := Tropic.Step.cmp_link q8 (Scale.v q3.sharp) q9 q12 (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q16)
   let q18 := Scale.R.val (rent a) - Scale.R.val (rent b) - tax z s
   let q19 := max q18 0
   let q20 := Tropic.Step.zero q8
   let q21 := Tropic.Op.sub q8 q19 q20
   let q22 := HB.ell (Slot.I s)
   let q23 := Slot.t s * Slot.nu s
   have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q25 := HB.b (Slot.I s)
   let q26 : (Tropic.Basis q8) := { base := 43, env := Tropic.fork q8 19 (Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q12) fun h => q11) (Tropic.fork q8 2 (fun h => q14) (Tropic.fork q8 3 (fun h =>
                                      Scale.v q3.h) fun h => Tropic.Step.cost q8 (Scale.v q3.h)))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q9) fun h => Tropic.Step.cost q8 q9) (Tropic.fork q8 7 (fun h => q15) (Tropic.fork q8 8
                                      (fun h => q19) fun h => q21)))) (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => Scale.R.val (rent a) - Scale.R.val (rent b)) fun h => Scale.R.val (rent b)) (Tropic.fork q8 12
                                      (fun h => Scale.R.val (rent a)) (Tropic.fork q8 13 (fun h => q18) fun h => (q10 + 2) * Slot.self s))) (Tropic.fork q8 16 (Tropic.fork q8 15 (fun h => Tropic.Op.sub q8 q19 q18) fun h => q20)
                                      (Tropic.fork q8 17 (fun h => Tropic.Op.sub q8 (Scale.R.val (rent a)) q14) (Tropic.fork q8 18 (fun h => -(Slot.mu s * Slot.nu s)) fun h => Slot.mu s * Slot.nu s))))) (Tropic.fork q8 29 (Tropic.fork q8 24
     (Tropic.fork q8 21 (Tropic.fork q8 20 (fun h => -(Slot.mu s * Slot.nu s) - Scale.R.val (rent b)) fun h => Tropic.Op.sub q8 (max (-(Slot.mu s * Slot.nu s) - Scale.R.val (rent b)) 0) (-(Slot.mu s * Slot.nu s) - Scale.R.val (rent b)))
     (Tropic.fork q8 22 (fun h => max (-(Slot.mu s * Slot.nu s) - Scale.R.val (rent b)) 0) (Tropic.fork q8 23 (fun h => q11 + Slot.mu s * Slot.nu s) fun h => Tropic.Op.sub q8 (q11 + Slot.mu s * Slot.nu s) ((q10 + 2) * Slot.self s))))
     (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Tropic.Op.sub q8 q12 q10) fun h => q10) (Tropic.fork q8 27 (fun h => Tropic.Op.sub q8 q12 q22) (Tropic.fork q8 28 (fun h => q22) fun h => q23 / 2)))) (Tropic.fork q8 34 (Tropic.fork q8 31
     (Tropic.fork q8 30 (fun h => q23) fun h => Tropic.Op.sub q8 (q23 / 2) (Slot.self s)) (Tropic.fork q8 32 (fun h => Slot.self s) (Tropic.fork q8 33 (fun h => Tropic.Op.sub q8 (Slot.mu s / Slot.b s) (Slot.nu s)) fun h => Slot.nu s)))
     (Tropic.fork q8 37 (Tropic.fork q8 35 (fun h => Slot.mu s / Slot.b s) (Tropic.fork q8 36 (fun h => Tropic.Op.sub q8 q25 (HB.a (Slot.I s))) fun h => HB.a (Slot.I s))) (Tropic.fork q8 38 (fun h => q25) (Tropic.fork q8 39 (fun h =>
     2 * Slot.a s) fun h => Tropic.Op.sub q8 q25 (2 * Slot.a s)))))) }
   have q27 := Tropic.spot_intro q8 q26 4 (Tropic.Step.cost q8 (Scale.v q3.h)) 43 rfl rfl
   have q28 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q4 (Scale.v q3.h)) q9)
   have q29 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q28)
   have q30 := @Iff.mp _ (¬Tropic.Cmp q8 q4 (Scale.v q3.h) q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))
   let q31 := Tropic.Step.two q8
   have q32 := Tropic.spot_intro q8 q26 3 (Scale.v q3.h) 43 rfl rfl
   have q33 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q4 (Scale.v q3.h)) q9)
   have q34 := Tropic.Mag.weak _ _ _ q31 _ _ q32 _ _ q27 (Tropic.Step.cost_lb q8 (Scale.v q3.h)) (Tropic.Step.cmp_z _ _ _ _ q30) q33
   have q35 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q27 q29) _ q34
   have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 0 q12 43 rfl rfl))) _ q35
   have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 0 q12 43 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 3 _ 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))) q17 _ q36
     (@Tropic.checked q8 q26 _ 43 rfl rfl)
   have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q26 _ _ (@Tropic.Mag.ofOne q8 q26 _ (Tropic.spot_intro q8 q26 0 q12 43 rfl rfl))) _ (@Tropic.Mag.plus q8 q26 _ _ (@Tropic.Mag.marked q8 q26 _ q9 _
     (@Tropic.spot_intro q8 q26 6 _ 43 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ q9 q28)) _ (@Tropic.Mag.weak q8 q26 _ q31 q9 _ (Tropic.spot_intro q8 q26 5 q9 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q26 6 _ 43 rfl rfl)
     (@Tropic.Step.cost_lb q8 q9) (Tropic.Step.cmp_z _ _ _ _ q16) q33))
   have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q26 0 q12 43 rfl rfl) _ _ (Tropic.spot_intro q8 q26 5 q9 43 rfl rfl) q16 q17 _ q38 (@Tropic.checked q8 q26 _ 43 rfl rfl)
   have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q26 _ (@Tropic.Lin.radd q8 q26 _ _ (@Tropic.spot_intro q8 q26 10 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q26 11 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q26 12 _ 43 rfl rfl)
     (@Tropic.Op.subRow q8 _ _))) _ (@Tropic.Lin.rzNeg q8 q26 _ (@Tropic.Lin.radd q8 q26 q18 _ (@Tropic.spot_intro q8 q26 13 q18 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q26 14 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q26 10 _ 43 rfl rfl)
     (@Tropic.Op.subRow q8 _ _)))
   have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q26 _ (@Tropic.Lin.radd q8 q26 q21 _ (Tropic.spot_intro q8 q26 9 q21 43 rfl rfl) q20 _ (@Tropic.spot_intro q8 q26 16 q20 43 rfl rfl) q19 _
     (@Tropic.spot_intro q8 q26 8 q19 43 rfl rfl) (@Tropic.Op.subRow q8 q19 q20))) _ (@Tropic.Lin.radd q8 q26 _ _ (@Tropic.spot_intro q8 q26 17 _ 43 rfl rfl) q14 _ (@Tropic.spot_intro q8 q26 2 q14 43 rfl rfl) _ _
     (@Tropic.spot_intro q8 q26 12 _ 43 rfl rfl) (@Tropic.Op.subRow q8 _ q14))
   have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q26 _ _ (@Tropic.spot_intro q8 q26 15 _ 43 rfl rfl) q18 _ (@Tropic.spot_intro q8 q26 13 q18 43 rfl rfl) q19 _ (@Tropic.spot_intro q8 q26 8 q19 43 rfl rfl)
     (@Tropic.Op.subRow q8 q19 q18)) _ q42
   have q44 := Tropic.spot_intro q8 q26 18 (-(Slot.mu s * Slot.nu s)) 43 rfl rfl
   have q45 := Tropic.spot_intro q8 q26 19 (Slot.mu s * Slot.nu s) 43 rfl rfl
   have q46 := Tropic.Lin.radd _ _ _ _ q44 _ _ q45 _ _ (Tropic.spot_intro q8 q26 16 q20 43 rfl rfl) (Tropic.Op.negRow q8 (Slot.mu s * Slot.nu s))
   have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q26 _ _ (@Tropic.spot_intro q8 q26 20 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q26 11 _ 43 rfl rfl) _ _ q44 (@Tropic.Op.subRow q8 _ _)) _ (@Tropic.Lin.rzNeg q8 q26 _
     (@Tropic.Lin.radd q8 q26 _ _ (@Tropic.spot_intro q8 q26 21 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q26 20 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q26 22 _ 43 rfl rfl) (@Tropic.Op.subRow q8 _ _)))
   have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q26 _ _ (@Tropic.spot_intro q8 q26 24 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q26 14 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q26 23 _ 43 rfl rfl) (@Tropic.Op.subRow q8 _ _)) _
     (@Tropic.Lin.rzNeg q8 q26 _ (@Tropic.Lin.radd q8 q26 q15 _ (Tropic.spot_intro q8 q26 7 q15 43 rfl rfl) q14 _ (@Tropic.spot_intro q8 q26 2 q14 43 rfl rfl) q11 _ (@Tropic.spot_intro q8 q26 1 q11 43 rfl rfl)
     (@Tropic.Op.subRow q8 q11 q14)))
   have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q26 _ (@Tropic.Lin.radd q8 q26 q11 _ (@Tropic.spot_intro q8 q26 1 q11 43 rfl rfl) _ _ q45 _ _ (@Tropic.spot_intro q8 q26 23 _ 43 rfl rfl) rfl)) _ q48
   have q50 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q46 _ q47) _ q49
   have q51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q41 _ q43) _ q50
   have q52 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q20)
   have q53 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q8 q26 16 q20 43 rfl rfl) q52
   have q54 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 16)) q53 2
   have q55 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q51) _ q54
   have q58 := Tropic.Lin.ofZero _ _ false q19 _ (@Tropic.Lin.rzNeg q8 q26 _ (@Tropic.Lin.radd q8 q26 q21 _ (Tropic.spot_intro q8 q26 9 q21 43 rfl rfl) q20 _ (Tropic.spot_intro q8 q26 16 q20 43 rfl rfl) q19 _
     (Tropic.spot_intro q8 q26 8 q19 43 rfl rfl) (@Tropic.Op.subRow q8 q19 q20)))
   have q59 := Tropic.Lin.ofGood _ _ false q19 false _ _ (Tropic.spot_intro q8 q26 16 q20 43 rfl rfl) rfl
   have q71 := Tropic.spot_intro q8 q26 17 (Tropic.Op.sub q8 (Scale.R.val (rent a)) q14) 43 rfl rfl
   have q72 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Scale.R.val (rent a)) q14)) (Tropic.Op.leSub q8 (Scale.R.val (rent a)) q14) (@Iff.mp _ _ (@RTrop.le q5 _ _) (@rent_upper z s x i a))
   have q80 := Tropic.Lin.ofGood _ _ true q21 false _ _ (@Tropic.spot_intro q8 q26 21 _ 43 rfl rfl) (@Tropic.Op.maxX q8 _ q20)
   have q83 := Tropic.spot_intro q8 q26 24 (Tropic.Op.sub q8 (q11 + Slot.mu s * Slot.nu s) ((q10 + 2) * Slot.self s)) 43 rfl rfl
   have q84 := @Iff.mp (q11 + Slot.mu s * Slot.nu s ≤ tax z s) (Tropic.Good q8 true true (Tropic.Op.sub q8 (q11 + Slot.mu s * Slot.nu s) ((q10 + 2) * Slot.self s))) (@Tropic.Op.leSub q8 _ _) (tax_covers z s)
   have q112 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q26 _ _ (@Tropic.spot_intro q8 q26 25 _ 43 rfl rfl) q10 _ (@Tropic.spot_intro q8 q26 26 q10 43 rfl rfl) q12 _ (Tropic.spot_intro q8 q26 0 q12 43 rfl rfl)
     (@Tropic.Op.subRow q8 q12 q10)) _ (@Tropic.Lin.rzNeg q8 q26 _ (@Tropic.Lin.radd q8 q26 _ _ (@Tropic.spot_intro q8 q26 27 _ 43 rfl rfl) q22 _ (Tropic.spot_intro q8 q26 28 q22 43 rfl rfl) q12 _ (Tropic.spot_intro q8 q26 0 q12 43 rfl rfl)
     (@Tropic.Op.subRow q8 q12 q22)))
   have q115 := Tropic.spot_intro q8 q26 25 (Tropic.Op.sub q8 q12 q10) 43 rfl rfl
   have q116 := @Iff.mp (1 ≤ q10) (Tropic.Good q8 true true (Tropic.Op.sub q8 q12 q10)) (Tropic.Op.leSub q8 q12 q10) (@And.left _ _ (@Ambient.bound_K0 _))
   have q119 := fun (q117 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q12 q22)) => @Iff.mp (q22 < 1) _ (Tropic.Op.ltNot q8 q22 q12) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q12 q22) (@Tropic.Step.sign_cover q8 _ q117))
   have q120 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q8 q26 27 _ 43 rfl rfl) (Classical.byContradiction q119)
   have q121 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 25))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q115 q116) (Tropic.Pack.spot (Nat.pow 43 27)) q120
   have q123 := fun (q111 : ¬Tropic.Promo q8 true q22 q10) => have q113 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q26 26 q10 43 rfl rfl) q111 :); have q114 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q22 _ q112) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26))) q113 :);
     (Tropic.Lin.finish q8 q26 true q22 true (Tropic.Pack.spot (Nat.pow 43 28)) (Tropic.spot_intro q8 q26 28 q22 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 43 25)) (Tropic.Pack.spot (Nat.pow 43 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 27)) (Tropic.Pack.spot (Nat.pow 43 28)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 25))) (Tropic.Pack.spot (Nat.pow 43 27))))
        (Tropic.Lin.plus _ _ _ _ _ q114 _ q121) 0 (@Tropic.checked q8 q26 _ 43 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 q20 q22) (@HB.ell_pos _)) :)
   have q125 := fun (q110 : ¬Tropic.Good q8 true false q10) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q123) (Tropic.Step.sign_cover _ _ q110)
   have q127 := Tropic.spot_intro q8 q26 32 (Slot.self s) 43 rfl rfl
   have q128 := Tropic.Op.flipMul q8 q23 (Tropic.Op.inv q8 2) (q23 / 2) (Tropic.Op.divRow q8 q23 2)
   have q129 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
   have q130 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q26 29 (q23 / 2) 43 rfl rfl) _ _ (Tropic.spot_intro q8 q26 30 q23 43 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q128 q129)
   have q131 := Tropic.Lin.rzPlus _ _ _ q130 _ (@Tropic.Lin.rzTimes q8 q26 _ (@Tropic.Lin.radd q8 q26 _ _ (@Tropic.spot_intro q8 q26 31 _ 43 rfl rfl) _ _ q127 _ _ (Tropic.spot_intro q8 q26 29 (q23 / 2) 43 rfl rfl)
     (@Tropic.Op.subRow q8 _ _)) 2)
   have q134 := fun (q132 : ¬Tropic.Good q8 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q8 true true (Slot.t s)) (Tropic.Op.ltNot q8 q20 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q132)
   have q136 := Tropic.spot_intro q8 q26 34 (Slot.nu s) 43 rfl rfl
   have q137 := Tropic.spot_intro q8 q26 35 (Slot.mu s / Slot.b s) 43 rfl rfl
   have q141 := fun (q139 : ¬Tropic.Good q8 true false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q8 true true q22) (Tropic.Op.ltNot q8 q20 q22) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q139)
   have q142 := Tropic.Step.prod_sign q8 (Slot.t s) q22 (Slot.t s * Slot.ell s) rfl false false (Classical.byContradiction q134) (Classical.byContradiction q141)
   let q143 := Tropic.Op.inv q8 q25
   have q145 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q26 _ (@Tropic.Lin.radd q8 q26 _ _ (@Tropic.spot_intro q8 q26 36 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q26 37 _ 43 rfl rfl) q25 _ (Tropic.spot_intro q8 q26 38 q25 43 rfl rfl)
     (@Tropic.Op.subRow q8 q25 _))) 2
   have q146 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q26 _ (@Tropic.Lin.rscale q8 q26 _ _ (@Tropic.spot_intro q8 q26 39 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q26 37 _ 43 rfl rfl) 1 2 (@Tropic.Op.scaleMul q8 _ _ _ 1 2 rfl
     (Tropic.Op.castRow q8 2)))) _ (@Tropic.Lin.radd q8 q26 _ _ (@Tropic.spot_intro q8 q26 40 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q26 39 _ 43 rfl rfl) q25 _ (Tropic.spot_intro q8 q26 38 q25 43 rfl rfl) (@Tropic.Op.subRow q8 q25 _))
   have q147 := Tropic.Lin.ofZero _ _ true q25 _ (Tropic.Lin.rzPlus _ _ _ q145 _ q146)
   have q148 := Tropic.spot_intro q8 q26 36 (Tropic.Op.sub q8 q25 (HB.a (Slot.I s))) 43 rfl rfl
   have q151 := fun (q149 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q25 (HB.a (Slot.I s)))) => Iff.mp (Tropic.Op.ltNot q8 (HB.a (Slot.I s)) q25) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q25 _)
     (@Tropic.Step.sign_cover q8 _ q149))
   have q152 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ q148 (Classical.byContradiction q151)
   have q153 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 36)) q152 2
   have q154 := Tropic.spot_intro q8 q26 40 (Tropic.Op.sub q8 q25 (2 * Slot.a s)) 43 rfl rfl
   have q155 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q25 (2 * Slot.a s))) (Tropic.Op.leSub q8 q25 (2 * Slot.a s)) (b_le s)
   have q156 := Tropic.Lin.plus _ _ _ _ _ q153 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 40))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q154 q155)
   have q158 := fun (q144 : ¬Tropic.Good q8 true false q25) => Tropic.Lin.finish q8 q26 true q25 false (Tropic.Pack.spot (Nat.pow 43 38)) (Tropic.spot_intro q8 q26 38 q25 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 36)) (Tropic.Pack.spot (Nat.pow 43 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 38))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 39)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 37)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 40))
     (Tropic.Pack.spot (Nat.pow 43 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 38)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 36)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 40)))))
     (Tropic.Lin.plus _ _ _ _ _ q147 _ q156) 0 (@Tropic.checked q8 q26 _ 43 rfl rfl) q144
   have q159 := Iff.mpr (Tropic.Step.inv_good q8 q25 q143 rfl true false) (Classical.byContradiction q158)
   have q160 := Tropic.Step.prod_sign q8 (Slot.t s * Slot.ell s) q143 (Slot.mu s / Slot.b s) (Tropic.Op.divRow q8 (Slot.t s * Slot.ell s) q25) false false q142 q159
   have q161 := fun (q138 : Tropic.Promo q8 false (Slot.nu s) (Slot.mu s / Slot.b s)) => Tropic.Step.promo_sign _ _ _ _ q138 q160
   have q162 := Tropic.spot_intro q8 q26 33 (Tropic.Op.sub q8 (Slot.mu s / Slot.b s) (Slot.nu s)) 43 rfl rfl
   have q163 := Tropic.Op.leSub q8 (Slot.mu s / Slot.b s) (Slot.nu s)
   have q164 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Slot.mu s / Slot.b s) (Slot.nu s))) q163 (And.left (Slot.nu_bounds s))
   have q165 := Tropic.Lin.ofGood _ _ _ (Slot.nu s) _ _ _ q162 q164
   have q166 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 35)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q137 q161) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 33))) q165
   have q167 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q26 _ _ _ (@Tropic.Lin.radd q8 q26 _ _ (@Tropic.spot_intro q8 q26 33 _ 43 rfl rfl) _ _ q136 _ _ (@Tropic.spot_intro q8 q26 35 _ 43 rfl rfl) (@Tropic.Op.subRow q8 _ _))) _ q166
   have q169 := fun (q135 : ¬Tropic.Good q8 true false (Slot.nu s)) => Tropic.Lin.finish q8 q26 true (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 43 34)) q136 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 33)) (Tropic.Pack.spot (Nat.pow 43 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 35)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 35)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 33))))) q167 0
     (@Tropic.checked q8 q26 _ 43 rfl rfl) q135
   have q170 := Tropic.Step.prod_sign q8 (Slot.t s) (Slot.nu s) q23 rfl false false (Classical.byContradiction q134) (Classical.byContradiction q169)
   have q171 := Tropic.Lin.ofGood _ _ _ (Slot.self s) false _ _ (Tropic.spot_intro q8 q26 30 q23 43 rfl rfl) q170
   have q172 := Tropic.spot_intro q8 q26 31 (Tropic.Op.sub q8 (q23 / 2) (Slot.self s)) 43 rfl rfl
   have q173 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (q23 / 2) (Slot.self s))) (Tropic.Op.leSub q8 (q23 / 2) (Slot.self s)) (@And.left _ _ (@Slot.self_bounds s))
   have q174 := Tropic.Lin.ofGood _ _ _ (Slot.self s) _ _ _ q172 q173
   have q175 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 31))) q174 2
   have q176 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 30)) q171 _ q175
   have q177 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (Slot.self s) _ q131) _ q176
   have q179 := fun (q126 : ¬Tropic.Good q8 true false (Slot.self s)) => Tropic.Lin.finish q8 q26 true (Slot.self s) false (Tropic.Pack.spot (Nat.pow 43 32)) q127 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 43 29)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 30)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 31)) (Tropic.Pack.spot
     (Nat.pow 43 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 29)))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 30)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 31))) 2))) q177 1
     (@Tropic.checked q8 q26 _ 43 rfl rfl) q126
   have q180 := Tropic.Step.prod_sign q8 q10 (Slot.self s) q11 rfl false false (Classical.byContradiction q125) (Classical.byContradiction q179)
   have q190 := fun (q1 : ¬AlmostLE q4 (Scale.R.val (rent a) - Scale.R.val (rent b)) (tax z s)) => have q63 := (fun (q62 : ¬Tropic.Cmp q8 q4 q12 q19) => q1 (@Iff.mpr _ _ (@Iff.refl _) q62) :); have q64 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q63) q17 :); have q66 := (fun (q57 : ¬Tropic.Cmp q8 q31 q19 q21) => have q60 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q26 9 q21 43 rfl rfl) q57 :);
     have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 16)) q59 (Tropic.Pack.spot (Nat.pow 43 9)) q60 :); (Tropic.Lin.finish q8 q26 false q19 false (Tropic.Pack.spot (Nat.pow 43 8))
     (Tropic.spot_intro q8 q26 8 q19 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 16))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.Pack.spot (Nat.pow 43 9)))) (Tropic.Lin.plus _ _ _ _ _ q58 _ q61) 0 (@Tropic.checked q8 q26 _ 43 rfl rfl) q64 :) :); have q68 := (fun
     (q56 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q19 q18)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q66) q64 (Tropic.Op.maxComp q8 q18 q20 q56) :); have q69 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q68) :); have q70 := (Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro q8 q26 15 _ 43 rfl rfl) q69 :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))) q70
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q71 q72) :); have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q26 0 q12 43 rfl rfl) _ _ (Tropic.spot_intro q8 q26 8 q19 43 rfl rfl)
     (Classical.byContradiction q63) q17 (Tropic.Mag.rootMark q8 q4) :); have q78 := (fun (q74 : Tropic.Promo q8 true q21 (max (-(Slot.mu s * Slot.nu s) - Scale.R.val (rent b)) 0)) => have q76 := (Tropic.Mag.plus _ _ _ _ q75 _
     (@Tropic.Mag.plus q8 q26 q4 _ (@Tropic.Mag.weak q8 q26 q4 q31 q19 _ (Tropic.spot_intro q8 q26 8 q19 43 rfl rfl) q21 _ (Tropic.spot_intro q8 q26 9 q21 43 rfl rfl) (Classical.byContradiction q66) q64 (@Tropic.Mag.twoMark q8 q4)) _
     (@Tropic.Mag.weak q8 q26 q4 q31 q21 _ (Tropic.spot_intro q8 q26 9 q21 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q26 22 _ 43 rfl rfl) (@Tropic.Step.promo_cmp q8 q21 _ _ q74) (@Tropic.Step.cmp_link q8 q31 q19 q21
     (Classical.byContradiction q66) q64) (@Tropic.Mag.twoMark q8 q4))) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 q26 22 _ 43 rfl rfl) _ _ (Tropic.spot_intro q8 q26 0 q12 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@rent_lower z s y j b)) (@Tropic.Step.cmp_link q8 q31 q21 _ (@Tropic.Step.promo_cmp q8 q21 _ _ q74) (@Tropic.Step.cmp_link q8 q31 q19 q21 (Classical.byContradiction q66) q64)) _ q76 (@Tropic.checked q8 q26 _ 43 rfl rfl) :);
     (Tropic.Mag.finish _ _ q77 :) :); have q79 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q8 q26 22 _ 43 rfl rfl) q78 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))) q79
     (Tropic.Pack.spot (Nat.pow 43 21)) q80 :); have q90 := (fun (q87 : Tropic.Good q8 true true q21) => have q88 := (Tropic.Step.sign_zero _ q21 (Tropic.Op.maxY q8 q18 q20) q87 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q66) q64 q88 :) :); have q92 := (fun (q40 : ¬Tropic.Promo q8 false q21 q15) => have q82 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q26 7 q15 43 rfl rfl) q40 :);
     have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q83 q84) (Tropic.Pack.spot (Nat.pow 43 7)) q82 :); have q86 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q55 _ q73) _ (Tropic.Lin.plus _ _ _ _ _ q81 _ q85) :); (Tropic.Lin.finish q8 q26 true q21 true (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.spot_intro q8 q26 9 q21 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 15)) (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Pack.spot (Nat.pow 43 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 18)) (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 20)) (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 21)) (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 24))
     (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 23)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 1))))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 16)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))) (Tropic.Pack.spot (Nat.pow 43 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Pack.spot
     (Nat.pow 43 7))))) q86 0 (@Tropic.checked q8 q26 _ 43 rfl rfl) q90 :) :); have q93 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q92) :); have q94 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q66) q64 :);
     have q97 := (fun (q13 : ¬Tropic.Cmp q8 q9 q12 q15) => have q95 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q26 7 q15 43 rfl rfl) _ _ (Tropic.spot_intro q8 q26 0 q12 43 rfl rfl) q13
     (Tropic.Step.cmp_link _ q31 _ _ q93 q94) _ (@Tropic.Mag.plus q8 q26 _ _ (@Tropic.Mag.weak q8 q26 _ q4 q12 _ (Tropic.spot_intro q8 q26 0 q12 43 rfl rfl) q19 _ (Tropic.spot_intro q8 q26 8 q19 43 rfl rfl)
     (Classical.byContradiction q63) q17 (@Tropic.Mag.leftMark q8 _ q4 _ (Tropic.Mag.leftMark _ _ _ _ q28))) _ (@Tropic.Mag.plus q8 q26 _ _ (@Tropic.Mag.weak q8 q26 _ q31 q19 _ (Tropic.spot_intro q8 q26 8 q19 43 rfl rfl) q21 _
     (Tropic.spot_intro q8 q26 9 q21 43 rfl rfl) (Classical.byContradiction q66) q64 q33) _ (@Tropic.Mag.weak q8 q26 _ q31 q21 _ (Tropic.spot_intro q8 q26 9 q21 43 rfl rfl) q15 _ (Tropic.spot_intro q8 q26 7 q15 43 rfl rfl) q93 q94 q33)))
     (@Tropic.checked q8 q26 _ 43 rfl rfl) :); have q96 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q39) q95 :); (Tropic.Mag.finish _ _ q96 :) :); have q99 := (fun (q6 : Tropic.Cmp q8 q9 q11 q12) => @Iff.mp _
     (¬Tropic.Cmp q8 q9 q12 q15) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q5 q11) q6) (Classical.byContradiction q97) :); have q103 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q92) :); have q105 := (fun
     (q102 : Tropic.Promo q8 true q11 q15) => Tropic.Step.promo_sign _ _ _ _ q102 (Tropic.Step.sign_cover _ _ q103) :); have q106 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q26 7 q15 43 rfl rfl) q105 :); have q182 := (fun
     (q109 : Tropic.Good q8 true true q11) => Tropic.Step.cmp_z _ _ _ _ q99 (Tropic.Step.sign_zero _ _ q180 q109) :); have q184 := (fun (q100 : ¬Tropic.Promo q8 true q11 q14) => have q101 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q8 q26 2 q14 43 rfl rfl) q100 :); have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))) q101 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))) q106 :);
     have q108 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q26 _ q11 _ (@Tropic.Lin.radd q8 q26 q15 _ (Tropic.spot_intro q8 q26 7 q15 43 rfl rfl) q14 _ (Tropic.spot_intro q8 q26 2 q14 43 rfl rfl) q11 _
     (Tropic.spot_intro q8 q26 1 q11 43 rfl rfl) (@Tropic.Op.subRow q8 q11 q14))) _ q107 :); (Tropic.Lin.finish q8 q26 true q11 true (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.spot_intro q8 q26 1 q11 43 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))))) q108 0 (@Tropic.checked q8 q26 _ 43 rfl rfl) q182 :) :); have q185 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q184) :);
     have q186 := (Tropic.Step.cmp_link _ q31 _ _ q185 (Tropic.Step.cmp_z _ _ _ _ q99) :); have q187 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q26 2 q14 43 rfl rfl) _ _ (Tropic.spot_intro q8 q26 0 q12 43 rfl rfl)
     (@Scale.R.mod q5 _) q186 (Tropic.Mag.rootMark q8 q9) :); have q188 := (Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q8 q26 1 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q26 2 q14 43 rfl rfl) q185 (Tropic.Step.cmp_z _ _ _ _ q99)
     (Tropic.Mag.twoMark q8 q9) :); have q189 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 43 rfl rfl) q99 q17 _ (Tropic.Mag.plus _ _ _ _ q187 _ q188)
     (@Tropic.checked q8 q26 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q189 :)
   exact Classical.byContradiction q190)

theorem Ticket.res_between {z : Station} {i j : ℕˢ}
    (a : z.Ticket s (z.fare z.q i + x) i)
    (b : z.Ticket t (z.fare z.q j + x) j) (ht : t ≤ s) (hm : z.Worn M) :
    (a.deck M).Budget z.u (b.deck M) (z.res s t) (z.tax t) := by
  have c : z.Ticket t (z.fare z.q i + x) i := ⟨b.live,a.wide,a.seat⟩
  have h : (c.deck M).Budget z.u (b.deck M) (Hom.id _) (z.tax t) := by
    rcases le_total i j with h|h
    · exact (c.ascend b h (by (set_option backward.isDefEq.respectTransparency false in
                               let q2 := z.toParams
                               let q3 := q2.toSettings
                               let q4 := Scale.v q3.sharp
                               let q5 := q3.q
                               let q6 := fare q2 q5 (hnatCast i)
                               let q7 := fare q2 q5 (hnatCast j)
                               let q8 := q6 + x + (q7 - q6)
                               let q9 := q7 + x
                               have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q11 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                               let q12 := q8 - q9
                               let q13 := max q12 0
                               let q14 := Tropic.Op.sub q11 q13 q12
                               let q15 : (Tropic.Basis q11) := { base := 25, env := Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => hintCast (hnatCast i) * HPrime.log q5 / hnatCast q3.n) (Tropic.fork q11 1 (fun h => x)
                                                                   fun h => q6 + x)) (Tropic.fork q11 3 (fun h => q7 - q6) (Tropic.fork q11 4 (fun h => hintCast (hnatCast j) * HPrime.log q5 / hnatCast q3.n) fun h => q8))) (Tropic.fork q11 8
                                 (Tropic.fork q11 6 (fun h => q9) (Tropic.fork q11 7 (fun h => q12) fun h => q14)) (Tropic.fork q11 9 (fun h => q13) (Tropic.fork q11 10 (fun h => Tropic.Op.sub q11 q13 (Tropic.Step.zero q11)) fun h =>
                                 Tropic.Step.zero q11))) }
                               have q16 := Tropic.spot_intro q11 q15 0 (hintCast (hnatCast i) * HPrime.log q5 / hnatCast q3.n) 25 rfl rfl
                               have q17 := Tropic.spot_intro q11 q15 4 (hintCast (hnatCast j) * HPrime.log q5 / hnatCast q3.n) 25 rfl rfl
                               have q18 := Tropic.Op.subRow q11 (hintCast (hnatCast j) * HPrime.log q5 / hnatCast q3.n) (hintCast (hnatCast i) * HPrime.log q5 / hnatCast q3.n)
                               have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q15 3 (q7 - q6) 25 rfl rfl) _ _ q16 _ _ q17 q18
                               have q20 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q11 q15 2 _ 25 rfl rfl) _ _ (Tropic.spot_intro q11 q15 3 (q7 - q6) 25 rfl rfl) _ _ (Tropic.spot_intro q11 q15 5 q8 25 rfl rfl) rfl
                               have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q20
                               have q22 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro q11 q15 1 x 25 rfl rfl) _ _ (@Tropic.spot_intro q11 q15 2 _ 25 rfl rfl) rfl
                               have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q15 8 q14 25 rfl rfl) _ _ (Tropic.spot_intro q11 q15 7 q12 25 rfl rfl) _ _ (Tropic.spot_intro q11 q15 9 q13 25 rfl rfl) (Tropic.Op.subRow q11 q13 q12)
                               have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q15 _ (@Tropic.Lin.radd q11 q15 q12 _ (@Tropic.spot_intro q11 q15 7 q12 25 rfl rfl) q9 _ (@Tropic.spot_intro q11 q15 6 q9 25 rfl rfl) q8 _
                                 (Tropic.spot_intro q11 q15 5 q8 25 rfl rfl) (@Tropic.Op.subRow q11 q8 q9))) _ q23
                               have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q15 _ (@Tropic.Lin.radd q11 q15 _ _ q17 x _ (Tropic.spot_intro q11 q15 1 x 25 rfl rfl) q9 _ (@Tropic.spot_intro q11 q15 6 q9 25 rfl rfl) rfl)) _ q24
                               have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q22 _ q21) _ q25
                               let q29 := Tropic.Step.one q11
                               let q31 := q3.bar
                               have q32 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q3.u) q31 q29) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                               have q33 := Tropic.Step.cmp_link q11 (Scale.v q3.r) q31 q29 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q32)
                               have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q11 q15 _ (@Tropic.Lin.radd q11 q15 _ _ q17 x _ (Tropic.spot_intro q11 q15 1 x 25 rfl rfl) q9 _ (@Tropic.spot_intro q11 q15 6 q9 25 rfl rfl) rfl) _
                                 (@Tropic.Lin.radd q11 q15 q12 _ (Tropic.spot_intro q11 q15 7 q12 25 rfl rfl) q9 _ (@Tropic.spot_intro q11 q15 6 q9 25 rfl rfl) q8 _ (Tropic.spot_intro q11 q15 5 q8 25 rfl rfl)
                                 (@Tropic.Op.subRow q11 q8 q9))) _ (@Tropic.Lin.rzPlus q11 q15 _ (@Tropic.Lin.rzNeg q11 q15 _ q23) _ (@Tropic.Lin.radd q11 q15 _ _ (@Tropic.spot_intro q11 q15 10 _ 25 rfl rfl) _ _
                                 (@Tropic.spot_intro q11 q15 11 _ 25 rfl rfl) q13 _ (Tropic.spot_intro q11 q15 9 q13 25 rfl rfl) (@Tropic.Op.subRow q11 q13 _)))
                               have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q11 q15 _ (@Tropic.Lin.rzNeg q11 q15 _ q22) _ (@Tropic.Lin.rzPlus q11 q15 _ q19 _ (@Tropic.Lin.rzNeg q11 q15 _ q20))) _ q36
                               have q38 := Tropic.spot_intro q11 q15 11 (Tropic.Step.zero q11) 25 rfl rfl
                               have q39 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q11)
                               have q40 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ q38 (Tropic.Step.of_zero _ _ true q39)
                               have q41 := Tropic.spot_intro q11 q15 10 (Tropic.Op.sub q11 q13 (Tropic.Step.zero q11)) 25 rfl rfl
                               have q50 := fun (q35 : ¬Tropic.Good q11 false false q14) => have q42 := (Tropic.Op.maxComp q11 q12 (Tropic.Step.zero q11) q35 :); have q43 := (Tropic.Step.of_zero _ (Tropic.Op.sub q11 q13
                                 (Tropic.Step.zero q11)) true q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))
                                 (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q41 q43) :); have q45 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q37) _ q44 :); have q48 := (fun (q46 : Tropic.Good q11 true true q14) =>
                                 have q47 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxX q11 q12 (Tropic.Step.zero q11)) q46 :); (q35 q47 :) :);
                                 (Tropic.Lin.finish q11 q15 true q14 true (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.spot_intro q11 q15 8 q14 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7))
                                    (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8))
                                    (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 11)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) q45 0
                                    (@Tropic.checked q11 q15 _ 25 rfl rfl) q48 :)
                               have q56 := fun (q1 : ¬AlmostLE q4 q8 q9) => have q30 := (fun (q28 : ¬Tropic.Cmp q11 q4 q29 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q28) :); have q34 := (Tropic.Step.cmp_link _ _ _ _
                                 (Classical.byContradiction q30) q33 :); have q52 := (fun (q27 : Tropic.Cmp q11 (Tropic.Step.two q11) q13 q14) => Tropic.Step.cmp_link _ _ _ _ q27 q34 (Classical.byContradiction q50) :);
                                 have q53 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q15 8 q14 25 rfl rfl) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q13 _ q26) (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 25 8))) q53 :); (Tropic.Lin.finish q11 q15 false q13 true (Tropic.Pack.spot (Nat.pow 25 9)) (@Tropic.spot_intro _ _ 9 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                               (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 0)))
                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3)))
                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4))
                                                                               (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                               (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                               (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                               (Nat.pow 25 8)))) q54 0 (@Tropic.checked q11 q15 _ 25 rfl rfl) q34 :)
                               exact Classical.byContradiction q56)) hm).bill.relax (by (set_option backward.isDefEq.respectTransparency false in
                                                                                         let q2 := z.toParams
                                                                                         let q3 := q2.toSettings
                                                                                         let q4 := Scale.v q3.u
                                                                                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                         let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                         let q7 := HB.b (Slot.I t)
                                                                                         have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                         let q9 := Slot.t t * Slot.nu t
                                                                                         let q10 := Tropic.Step.one q6
                                                                                         let q11 := q2.K0 + 2
                                                                                         let q12 := Tropic.Op.inv q6 2
                                                                                         let q13 := 0 - tax z t
                                                                                         let q14 := q11 * Slot.self t
                                                                                         let q15 := Tropic.Step.zero q6
                                                                                         let q16 := max q13 0
                                                                                         let q17 := Tropic.Op.sub q6 q16 q13
                                                                                         let q18 : (Tropic.Basis q6) := { base := 27, env := Tropic.fork q6 11 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h =>
                                                                                                                            Tropic.Op.sub q6 q7 (HB.a (Slot.I t))) (Tropic.fork q6 1 (fun h => HB.a (Slot.I t)) fun h => q7)) (Tropic.fork q6 3
                                                                                                                            (fun h => 2 * Slot.a t) (Tropic.fork q6 4 (fun h => Tropic.Op.sub q6 q7 (2 * Slot.a t)) fun h => Tropic.Op.sub q6
                                                                                                                            (Slot.mu t / Slot.b t) (Slot.nu t)))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Slot.nu t) (Tropic.fork q6 7
                                                                                                                            (fun h => Slot.mu t / Slot.b t) fun h => q9 / 2)) (Tropic.fork q6 9 (fun h => q9) (Tropic.fork q6 10 (fun h =>
                                                                                                                            Tropic.Op.sub q6 (q9 / 2) (Slot.self t)) fun h => Slot.self t)))) (Tropic.fork q6 17 (Tropic.fork q6 14
                                                                                           (Tropic.fork q6 12 (fun h => 2) (Tropic.fork q6 13 (fun h => q10) fun h => q2.K0)) (Tropic.fork q6 15 (fun h => q11) (Tropic.fork q6 16 (fun h =>
                                                                                           Tropic.Op.sub q6 q10 q2.K0) fun h => q12))) (Tropic.fork q6 20 (Tropic.fork q6 18 (fun h => q13) (Tropic.fork q6 19 (fun h => q14) fun h => q15))
                                                                                           (Tropic.fork q6 21 (fun h => q17) (Tropic.fork q6 22 (fun h => q16) fun h => Tropic.Op.sub q6 q16 q15)))) }
                                                                                         have q19 := Tropic.spot_intro q6 q18 0 (Tropic.Op.sub q6 q7 (HB.a (Slot.I t))) 27 rfl rfl
                                                                                         have q20 := Tropic.spot_intro q6 q18 1 (HB.a (Slot.I t)) 27 rfl rfl
                                                                                         have q21 := Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ (Tropic.spot_intro q6 q18 2 q7 27 rfl rfl) (Tropic.Op.subRow q6 q7 (HB.a (Slot.I t)))
                                                                                         have q22 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) 2
                                                                                         have q23 := Tropic.spot_intro q6 q18 3 (2 * Slot.a t) 27 rfl rfl
                                                                                         have q24 := Tropic.Op.scaleMul q6 2 (HB.a (Slot.I t)) (2 * Slot.a t) 1 2 rfl (Tropic.Op.castRow q6 2)
                                                                                         have q25 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q23 _ _ q20 _ _ q24)
                                                                                         have q26 := Tropic.Lin.rzPlus _ _ _ q25 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 4 _ 27 rfl rfl) _ _ q23 q7 _
                                                                                           (Tropic.spot_intro q6 q18 2 q7 27 rfl rfl) (@Tropic.Op.subRow q6 q7 _))
                                                                                         have q27 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q26)
                                                                                         have q30 := fun (q28 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q7 (HB.a (Slot.I t)))) => Iff.mp (Tropic.Op.ltNot q6 (HB.a (Slot.I t)) q7) (HB.lt
                                                                                           (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q7 _) (@Tropic.Step.sign_cover q6 _ q28))
                                                                                         have q31 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ q19 (Classical.byContradiction q30)
                                                                                         have q32 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 0)) q31 2
                                                                                         have q33 := Tropic.spot_intro q6 q18 4 (Tropic.Op.sub q6 q7 (2 * Slot.a t)) 27 rfl rfl
                                                                                         have q34 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q7 (2 * Slot.a t))) (Tropic.Op.leSub q6 q7 (2 * Slot.a t)) (b_le t)
                                                                                         have q35 := Tropic.Lin.plus _ _ _ _ _ q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q33 q34)
                                                                                         have q38 := Tropic.spot_intro q6 q18 6 (Slot.nu t) 27 rfl rfl
                                                                                         have q39 := Tropic.spot_intro q6 q18 7 (Slot.mu t / Slot.b t) 27 rfl rfl
                                                                                         have q40 := Tropic.spot_intro q6 q18 5 (Tropic.Op.sub q6 (Slot.mu t / Slot.b t) (Slot.nu t)) 27 rfl rfl
                                                                                         have q41 := Tropic.Op.leSub q6 (Slot.mu t / Slot.b t) (Slot.nu t)
                                                                                         have q42 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.mu t / Slot.b t) (Slot.nu t))) q41 (And.left (Slot.nu_bounds t))
                                                                                         have q43 := Tropic.Lin.ofGood _ _ _ (Slot.nu t) _ _ _ q40 q42
                                                                                         let q48 := Tropic.Step.two q6
                                                                                         have q49 := Tropic.spot_intro q6 q18 11 (Slot.self t) 27 rfl rfl
                                                                                         have q50 := Tropic.Op.flipMul q6 q9 q12 (q9 / 2) (Tropic.Op.divRow q6 q9 2)
                                                                                         have q51 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                                                                         have q52 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q18 8 (q9 / 2) 27 rfl rfl) _ _ (Tropic.spot_intro q6 q18 9 q9 27 rfl rfl) _ _
                                                                                           (Tropic.Op.scaleMul _ _ _ _ _ _ q50 q51)
                                                                                         have q53 := Tropic.Lin.rzPlus _ _ _ q52 _ (@Tropic.Lin.rzTimes q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _
                                                                                           (@Tropic.spot_intro q6 q18 10 _ 27 rfl rfl) _ _ q49 _ _ (Tropic.spot_intro q6 q18 8 (q9 / 2) 27 rfl rfl) (@Tropic.Op.subRow q6 _ _)) 2)
                                                                                         have q55 := Tropic.spot_intro q6 q18 10 (Tropic.Op.sub q6 (q9 / 2) (Slot.self t)) 27 rfl rfl
                                                                                         have q56 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (q9 / 2) (Slot.self t))) (Tropic.Op.leSub q6 (q9 / 2) (Slot.self t)) (@And.left _ _
                                                                                           (@Slot.self_bounds t))
                                                                                         have q57 := Tropic.Lin.ofGood _ _ _ (Slot.self t) _ _ _ q55 q56
                                                                                         have q58 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) q57 2
                                                                                         have q63 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q18 21 q17 27 rfl rfl) _ _ (Tropic.spot_intro q6 q18 18 q13 27 rfl rfl) _ _
                                                                                           (Tropic.spot_intro q6 q18 22 q16 27 rfl rfl) (Tropic.Op.subRow q6 q16 q13)
                                                                                         have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 q13 _ (@Tropic.spot_intro q6 q18 18 q13 27 rfl rfl) q14 _
                                                                                           (@Tropic.spot_intro q6 q18 19 q14 27 rfl rfl) q15 _ (@Tropic.spot_intro q6 q18 20 q15 27 rfl rfl) (@Tropic.Op.subRow q6 q15 q14))) _ q63
                                                                                         have q65 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15)
                                                                                         have q66 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q6 q18 20 q15 27 rfl rfl) q65
                                                                                         have q67 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q64) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20))) q66
                                                                                         have q72 := @Iff.mp _ (¬Tropic.Cmp q6 q48 (Scale.v q3.G) q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
                                                                                         have q73 := Tropic.Step.cmp_link q6 (Scale.v q3.sharp) (Scale.v q3.G) q10 (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q72)
                                                                                         have q82 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 23 _ 27 rfl rfl) q15 _
                                                                                           (Tropic.spot_intro q6 q18 20 q15 27 rfl rfl) q16 _ (Tropic.spot_intro q6 q18 22 q16 27 rfl rfl) (@Tropic.Op.subRow q6 q16 q15)))
                                                                                         have q83 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15)
                                                                                         have q84 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q6 q18 20 q15 27 rfl rfl) q83
                                                                                         have q85 := Tropic.Lin.ofGood _ _ true q16 false _ _ (@Tropic.spot_intro q6 q18 23 _ 27 rfl rfl) (Tropic.Op.maxY q6 q13 q15)
                                                                                         have q86 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 20)) q84 (Tropic.Pack.spot (Nat.pow 27 23)) q85
                                                                                         have q88 := fun (q81 : ¬Tropic.Good q6 true false q16) => Tropic.Lin.finish q6 q18 true q16 false (Tropic.Pack.spot (Nat.pow 27 22))
                                                                                           (Tropic.spot_intro q6 q18 22 q16 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                           (Nat.pow 27 23)) (Tropic.Pack.spot (Nat.pow 27 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 22))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                           (Nat.pow 27 20)) (Tropic.Pack.spot (Nat.pow 27 23)))) (Tropic.Lin.plus _ _ _ _ _ q82 _ q86) 0 (@Tropic.checked q6 q18 _ 27 rfl rfl) q81
                                                                                         have q105 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q18 12 2 27 rfl rfl) _ _ (Tropic.spot_intro q6 q18 13 q10 27 rfl rfl) _ _
                                                                                           (Tropic.Op.castRow q6 2)
                                                                                         have q106 := Tropic.Lin.rzPlus _ _ _ q105 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 14 _ 27 rfl rfl) _ _
                                                                                           (Tropic.spot_intro q6 q18 12 2 27 rfl rfl) q11 _ (@Tropic.spot_intro q6 q18 15 q11 27 rfl rfl) rfl))
                                                                                         have q107 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 16 _ 27 rfl rfl) _ _
                                                                                           (@Tropic.spot_intro q6 q18 14 _ 27 rfl rfl) q10 _ (Tropic.spot_intro q6 q18 13 q10 27 rfl rfl) (@Tropic.Op.subRow q6 q10 _)) _
                                                                                           (@Tropic.Lin.rzTimes q6 q18 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.rscale q6 q18 q12 _ (Tropic.spot_intro q6 q18 17 q12 27 rfl rfl) q10 _
                                                                                           (Tropic.spot_intro q6 q18 13 q10 27 rfl rfl) 2 1 q51)) 3)
                                                                                         have q108 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q106 _ q107)
                                                                                         have q110 := Tropic.spot_intro q6 q18 16 (Tropic.Op.sub q6 q10 q2.K0) 27 rfl rfl
                                                                                         have q111 := @Iff.mp (1 ≤ q2.K0) (Tropic.Good q6 true true (Tropic.Op.sub q6 q10 q2.K0)) (@Tropic.Op.leSub q6 q10 _) (@And.left _ _
                                                                                           (@Ambient.bound_K0 _))
                                                                                         have q114 := fun (q104 : ¬Tropic.Promo q6 true q12 q11) => have q109 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                           (Tropic.spot_intro q6 q18 15 q11 27 rfl rfl) q104 :); have q112 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 27 15))) q109 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q110 q111) :);
                                                                                           (Tropic.Lin.finish q6 q18 true q12 true (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.spot_intro q6 q18 17 q12 27 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 12)) 1) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 13)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                              (Nat.pow 27 14)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))))
                                                                                              (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 17)) 2) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 13)) 1)))) 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15)))
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))))) (Tropic.Lin.plus _ _ _ _ _ q108 _ q112) 5 (@Tropic.checked q6 q18 _ 27 rfl rfl)
                                                                                              (Tropic.Op.scalePos _ _ _ _ q51) :)
                                                                                         have q116 := fun (q103 : ¬Tropic.Good q6 true false q11) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q114)
                                                                                           (Tropic.Step.sign_cover _ _ q103)
                                                                                         have q121 := fun (q119 : Tropic.Promo q6 false q14 q16) => Tropic.Step.promo_sign _ _ _ _ q119 (Classical.byContradiction q88)
                                                                                         have q122 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 22 q16 27 rfl rfl) q121
                                                                                         have q128 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q6 q18 20 q15 27 rfl rfl) q65
                                                                                         have q129 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q14 _ q64) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20))) q128
                                                                                         have q141 := fun (q139 : ¬Tropic.Good q6 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q6 true true (Slot.t t))
                                                                                           (Tropic.Op.ltNot q6 q15 (Slot.t t)) (Slot.t_pos t) (Tropic.Step.sign_cover _ _ q139)
                                                                                         have q148 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) (@Tropic.Lin.ofGood q6 q18 _ q9 _ _ _ q55 q56) 2
                                                                                         have q159 := fun (q157 : ¬Tropic.Good q6 true false (HB.ell (Slot.I t))) => @Iff.mp (0 < HB.ell (Slot.I t)) (¬Tropic.Good q6 true true (HB.ell
                                                                                           (Slot.I t))) (Tropic.Op.ltNot q6 q15 (HB.ell (Slot.I t))) (HB.ell_pos (Slot.I t)) (Tropic.Step.sign_cover _ _ q157)
                                                                                         have q160 := Tropic.Step.prod_sign q6 (Slot.t t) (HB.ell (Slot.I t)) (Slot.t t * Slot.ell t) rfl false false (Classical.byContradiction q141)
                                                                                           (Classical.byContradiction q159)
                                                                                         have q165 := fun (q1 : ¬AlmostLE q4 0 (tax z t)) => have q71 := (fun (q70 : ¬Tropic.Cmp q6 q4 q10 q16) => q1 (@Iff.mpr _ _ (@Iff.refl _) q70) :);
                                                                                           have q74 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) q73 :); have q91 := (fun (q80 : Tropic.Good q6 true true q16) =>
                                                                                           have q89 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q88) q80 :); (Tropic.Step.cmp_link _ _ _ _
                                                                                           (Classical.byContradiction q71) q73 q89 :) :); have q93 := (fun (q76 : ¬Tropic.Cmp q6 q48 q16 (Tropic.Op.sub q6 q16 q15)) =>
                                                                                           have q77 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q6 q18 23 _ 27 rfl rfl) q76 :); have q78 := (Tropic.Lin.plus _ _ _ _
                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20))) q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 23))) q77 :);
                                                                                           have q79 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q16 _ (@Tropic.Lin.radd q6 q18 _ _
                                                                                           (@Tropic.spot_intro q6 q18 23 _ 27 rfl rfl) q15 _ (Tropic.spot_intro q6 q18 20 q15 27 rfl rfl) q16 _ (Tropic.spot_intro q6 q18 22 q16 27 rfl rfl)
                                                                                           (@Tropic.Op.subRow q6 q16 q15))) _ q78 :); (Tropic.Lin.finish q6 q18 true q16 true (Tropic.Pack.spot (Nat.pow 27 22))
                                                                                           (Tropic.spot_intro q6 q18 22 q16 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 23))
                                                                                           (Tropic.Pack.spot (Nat.pow 27 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 22)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 27 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 23))))) q79 0 (@Tropic.checked q6 q18 _ 27 rfl rfl) q91 :) :); have q95 := (fun
                                                                                           (q75 : ¬Tropic.Good q6 false false q17) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q93) q74 (Tropic.Op.maxComp q6 q13 q15 q75) :);
                                                                                           have q97 := (fun (q69 : Tropic.Cmp q6 q48 q16 q17) => Tropic.Step.cmp_link _ _ _ _ q69 q74 (Classical.byContradiction q95) :);
                                                                                           have q98 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 21 q17 27 rfl rfl) q97 :); have q101 := (fun
                                                                                           (q62 : ¬Tropic.Promo q6 false q16 q14) => have q68 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 19 q14 27 rfl rfl) q62 :);
                                                                                           have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 19)) q68 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21))) q98 :);
                                                                                           (Tropic.Lin.finish q6 q18 true q16 true (Tropic.Pack.spot (Nat.pow 27 22)) (Tropic.spot_intro q6 q18 22 q16 27 rfl rfl) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.spot
                                                                                           (Nat.pow 27 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 21))
                                                                                           (Tropic.Pack.spot (Nat.pow 27 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 22))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20))))
                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21))))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q99) 0
                                                                                           (@Tropic.checked q6 q18 _ 27 rfl rfl) q91 :) :); have q102 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q101) :); have q125 := (fun
                                                                                           (q123 : Tropic.Cmp q6 q48 q14 q17) => Tropic.Step.cmp_link _ _ _ _ q123 (Tropic.Step.cmp_link _ q48 _ _ q102 q74) (Classical.byContradiction q95) :);
                                                                                           have q126 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 21 q17 27 rfl rfl) q125 :); have q127 := (Tropic.Lin.plus _ _ _ _
                                                                                           (Tropic.Pack.spot (Nat.pow 27 22)) q122 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21))) q126 :); have q131 := (fun
                                                                                           (q118 : ¬Tropic.Good q6 true true q14) => Tropic.Lin.finish q6 q18 true q14 true (Tropic.Pack.spot (Nat.pow 27 19))
                                                                                           (Tropic.spot_intro q6 q18 19 q14 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20)))))
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 21)) (Tropic.Pack.spot (Nat.pow 27 18))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 27 22))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 22)) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 27 21))))) (Tropic.Lin.plus _ _ _ _ _ q129 _ q127) 0 (@Tropic.checked q6 q18 _ 27 rfl rfl) q118 :); have q133 := (fun
                                                                                           (q61 : Tropic.Good q6 true false (Slot.self t)) => have q117 := (Tropic.Step.prod_sign q6 q11 (Slot.self t) q14 rfl false false
                                                                                           (Classical.byContradiction q116) q61 :); have q132 := (Tropic.Step.sign_zero _ _ q117 (Classical.byContradiction q131) :);
                                                                                           (Tropic.Step.cmp_link _ q48 _ _ q102 q74 q132 :) :); have q135 := (fun (q47 : ¬Tropic.Cmp q6 q48 (Slot.self t) q9) =>
                                                                                           have q54 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q18 9 q9 27 rfl rfl) q47 :); have q59 := (Tropic.Lin.plus _ _ _ _
                                                                                           (Tropic.Pack.spot (Nat.pow 27 9)) q54 _ q58 :); have q60 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (Slot.self t) _ q53) _ q59 :);
                                                                                           (Tropic.Lin.finish q6 q18 true (Slot.self t) false (Tropic.Pack.spot (Nat.pow 27 11)) q49 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 8)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 9)) 1)))
                                                                                           (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 27 8)))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 27 10))) 2))) q60 1 (@Tropic.checked q6 q18 _ 27 rfl rfl) q133 :) :); have q138 := (fun (q136 : Tropic.Good q6 false false (Slot.self t)) =>
                                                                                           have q137 := (Tropic.Step.prod_right q6 q11 (Slot.self t) q14 rfl q136 :); (Tropic.Step.cmp_link _ q48 _ _ q102 q74 q137 :) :); have q146 := (fun
                                                                                           (q144 : Tropic.Promo q6 true q9 (Slot.self t)) => Tropic.Step.promo_sign _ _ _ _ q144 (Tropic.Step.sign_cover _ _ q133) :);
                                                                                           have q147 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q49 q146) 2 :);
                                                                                           have q149 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q9 _ q53) _ (Tropic.Lin.plus _ _ _ _ _ q147 _ q148) :); have q151 := (fun
                                                                                           (q143 : ¬Tropic.Good q6 true true q9) => Tropic.Lin.finish q6 q18 true q9 true (Tropic.Pack.spot (Nat.pow 27 9))
                                                                                           (Tropic.spot_intro q6 q18 9 q9 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                           (Nat.pow 27 8)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 9)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                           (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) 2)) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 27 10))) 2))) q149 0 (@Tropic.checked q6 q18 _ 27 rfl rfl) q143 :); have q154 := (fun (q46 : Tropic.Good q6 true false (Slot.nu t)) =>
                                                                                           have q142 := (Tropic.Step.prod_sign q6 (Slot.t t) (Slot.nu t) q9 rfl false false (Classical.byContradiction q141) q46 :);
                                                                                           have q152 := (Tropic.Step.sign_zero _ _ q142 (Classical.byContradiction q151) :); (Tropic.Step.cmp_link _ _ _ _
                                                                                           (Classical.byContradiction q135) q138 q152 :) :); have q156 := (fun (q37 : ¬Tropic.Promo q6 false (Slot.nu t) (Slot.mu t / Slot.b t)) =>
                                                                                           have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q39 q37) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 27 5))) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ _ _ (@Tropic.Lin.radd q6 q18 _ _
                                                                                           (@Tropic.spot_intro q6 q18 5 _ 27 rfl rfl) _ _ q38 _ _ (@Tropic.spot_intro q6 q18 7 _ 27 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ q44 :);
                                                                                           (Tropic.Lin.finish q6 q18 true (Slot.nu t) false (Tropic.Pack.spot (Nat.pow 27 6)) q38 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                           (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) q45 0 (@Tropic.checked q6 q18 _ 27 rfl rfl) q154 :) :);
                                                                                           have q163 := (fun (q36 : Tropic.Good q6 true false q7) => have q161 := (Tropic.Step.prod_sign q6 (Slot.t t * Slot.ell t) (Tropic.Op.inv q6 q7)
                                                                                           (Slot.mu t / Slot.b t) (Tropic.Op.divRow q6 (Slot.t t * Slot.ell t) q7) false false q160 (@Iff.mpr _ _
                                                                                           (@Tropic.Step.inv_good q6 q7 _ rfl _ _) q36) :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q156) q161 :) :);
                                                                                           (Tropic.Lin.finish q6 q18 true q7 false (Tropic.Pack.spot (Nat.pow 27 2)) (@Tropic.spot_intro _ _ 2 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                              (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1)))
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                              (Tropic.Pack.spot (Nat.pow 27 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 1)) 2)))) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))))
                                                                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))))
                                                                                              (Tropic.Lin.plus _ _ _ _ _ q27 _ q35) 0 (@Tropic.checked q6 q18 _ 27 rfl rfl) q163 :)
                                                                                         exact Classical.byContradiction q165))
    refine (b.ascend c h (by (set_option backward.isDefEq.respectTransparency false in
                              let q2 := z.toParams
                              let q3 := q2.toSettings
                              let q4 := Scale.v q3.sharp
                              let q5 := q3.q
                              let q6 := fare q2 q5 (hnatCast j)
                              let q7 := fare q2 q5 (hnatCast i)
                              let q8 := q6 + x + (q7 - q6)
                              let q9 := q7 + x
                              have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q11 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                              let q12 := q8 - q9
                              let q13 := max q12 0
                              let q14 := Tropic.Op.sub q11 q13 q12
                              let q15 : (Tropic.Basis q11) := { base := 25, env := Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => hintCast (hnatCast j) * HPrime.log q5 / hnatCast q3.n) (Tropic.fork q11 1 (fun h => x)
                                                                  fun h => q6 + x)) (Tropic.fork q11 3 (fun h => q7 - q6) (Tropic.fork q11 4 (fun h => hintCast (hnatCast i) * HPrime.log q5 / hnatCast q3.n) fun h => q8))) (Tropic.fork q11 8
                                (Tropic.fork q11 6 (fun h => q9) (Tropic.fork q11 7 (fun h => q12) fun h => q14)) (Tropic.fork q11 9 (fun h => q13) (Tropic.fork q11 10 (fun h => Tropic.Op.sub q11 q13 (Tropic.Step.zero q11)) fun h =>
                                Tropic.Step.zero q11))) }
                              have q16 := Tropic.spot_intro q11 q15 0 (hintCast (hnatCast j) * HPrime.log q5 / hnatCast q3.n) 25 rfl rfl
                              have q17 := Tropic.spot_intro q11 q15 4 (hintCast (hnatCast i) * HPrime.log q5 / hnatCast q3.n) 25 rfl rfl
                              have q18 := Tropic.Op.subRow q11 (hintCast (hnatCast i) * HPrime.log q5 / hnatCast q3.n) (hintCast (hnatCast j) * HPrime.log q5 / hnatCast q3.n)
                              have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q15 3 (q7 - q6) 25 rfl rfl) _ _ q16 _ _ q17 q18
                              have q20 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q11 q15 2 _ 25 rfl rfl) _ _ (Tropic.spot_intro q11 q15 3 (q7 - q6) 25 rfl rfl) _ _ (Tropic.spot_intro q11 q15 5 q8 25 rfl rfl) rfl
                              have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q20
                              have q22 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro q11 q15 1 x 25 rfl rfl) _ _ (@Tropic.spot_intro q11 q15 2 _ 25 rfl rfl) rfl
                              have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q15 8 q14 25 rfl rfl) _ _ (Tropic.spot_intro q11 q15 7 q12 25 rfl rfl) _ _ (Tropic.spot_intro q11 q15 9 q13 25 rfl rfl) (Tropic.Op.subRow q11 q13 q12)
                              have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q15 _ (@Tropic.Lin.radd q11 q15 q12 _ (@Tropic.spot_intro q11 q15 7 q12 25 rfl rfl) q9 _ (@Tropic.spot_intro q11 q15 6 q9 25 rfl rfl) q8 _
                                (Tropic.spot_intro q11 q15 5 q8 25 rfl rfl) (@Tropic.Op.subRow q11 q8 q9))) _ q23
                              have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q15 _ (@Tropic.Lin.radd q11 q15 _ _ q17 x _ (Tropic.spot_intro q11 q15 1 x 25 rfl rfl) q9 _ (@Tropic.spot_intro q11 q15 6 q9 25 rfl rfl) rfl)) _ q24
                              have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q22 _ q21) _ q25
                              let q29 := Tropic.Step.one q11
                              let q31 := q3.bar
                              have q32 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q3.u) q31 q29) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                              have q33 := Tropic.Step.cmp_link q11 (Scale.v q3.r) q31 q29 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q32)
                              have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q11 q15 _ (@Tropic.Lin.radd q11 q15 _ _ q17 x _ (Tropic.spot_intro q11 q15 1 x 25 rfl rfl) q9 _ (@Tropic.spot_intro q11 q15 6 q9 25 rfl rfl) rfl) _
                                (@Tropic.Lin.radd q11 q15 q12 _ (Tropic.spot_intro q11 q15 7 q12 25 rfl rfl) q9 _ (@Tropic.spot_intro q11 q15 6 q9 25 rfl rfl) q8 _ (Tropic.spot_intro q11 q15 5 q8 25 rfl rfl)
                                (@Tropic.Op.subRow q11 q8 q9))) _ (@Tropic.Lin.rzPlus q11 q15 _ (@Tropic.Lin.rzNeg q11 q15 _ q23) _ (@Tropic.Lin.radd q11 q15 _ _ (@Tropic.spot_intro q11 q15 10 _ 25 rfl rfl) _ _
                                (@Tropic.spot_intro q11 q15 11 _ 25 rfl rfl) q13 _ (Tropic.spot_intro q11 q15 9 q13 25 rfl rfl) (@Tropic.Op.subRow q11 q13 _)))
                              have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q11 q15 _ (@Tropic.Lin.rzNeg q11 q15 _ q22) _ (@Tropic.Lin.rzPlus q11 q15 _ q19 _ (@Tropic.Lin.rzNeg q11 q15 _ q20))) _ q36
                              have q38 := Tropic.spot_intro q11 q15 11 (Tropic.Step.zero q11) 25 rfl rfl
                              have q39 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q11)
                              have q40 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ q38 (Tropic.Step.of_zero _ _ true q39)
                              have q41 := Tropic.spot_intro q11 q15 10 (Tropic.Op.sub q11 q13 (Tropic.Step.zero q11)) 25 rfl rfl
                              have q50 := fun (q35 : ¬Tropic.Good q11 false false q14) => have q42 := (Tropic.Op.maxComp q11 q12 (Tropic.Step.zero q11) q35 :); have q43 := (Tropic.Step.of_zero _ (Tropic.Op.sub q11 q13
                                (Tropic.Step.zero q11)) true q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))
                                (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q41 q43) :); have q45 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q37) _ q44 :); have q48 := (fun (q46 : Tropic.Good q11 true true q14) =>
                                have q47 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxX q11 q12 (Tropic.Step.zero q11)) q46 :); (q35 q47 :) :);
                                (Tropic.Lin.finish q11 q15 true q14 true (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.spot_intro q11 q15 8 q14 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7))
                                   (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8))
                                   (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 11)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) q45 0
                                   (@Tropic.checked q11 q15 _ 25 rfl rfl) q48 :)
                              have q56 := fun (q1 : ¬AlmostLE q4 q8 q9) => have q30 := (fun (q28 : ¬Tropic.Cmp q11 q4 q29 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q28) :); have q34 := (Tropic.Step.cmp_link _ _ _ _
                                (Classical.byContradiction q30) q33 :); have q52 := (fun (q27 : Tropic.Cmp q11 (Tropic.Step.two q11) q13 q14) => Tropic.Step.cmp_link _ _ _ _ q27 q34 (Classical.byContradiction q50) :);
                                have q53 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q15 8 q14 25 rfl rfl) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q13 _ q26) (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 25 8))) q53 :); (Tropic.Lin.finish q11 q15 false q13 true (Tropic.Pack.spot (Nat.pow 25 9)) (@Tropic.spot_intro _ _ 9 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 0)))
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3)))
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4))
                                                                              (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 25 8)))) q54 0 (@Tropic.checked q11 q15 _ 25 rfl rfl) q34 :)
                              exact Classical.byContradiction q56)) hm).bill.reverse.relax ?_
    have u := c.vol hm
    have v := b.vol hm
    rw [add_sub_cancel_left] at u v
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := z.toSettings
     let q3 := Scale.v q2.u
     let q4 := Roof.fast (Settings.roof q2)
     let q5 := Scale.R.val (Bundle.vol (deck c M) q4)
     let q6 := Scale.R.val (Bundle.vol (deck b M) q4)
     let q7 := 0 + (q5 - q6)
     have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
     let q11 := q7 - tax z t
     let q12 := max q11 0
     let q13 := Tropic.Op.sub q10 q12 (Tropic.Step.zero q10)
     let q14 := Tropic.Step.one q10
     let q15 := q2.bar
     let q16 : (Tropic.Basis q10) := { base := 49, env := Tropic.fork q10 12 (Tropic.fork q10 5 (Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => max (Scale.R.val (rent c) - Scale.R.val (rent b) - tax z t) 0) (Tropic.fork q10 1 (fun h => q14)
                                         fun h => q12)) (Tropic.fork q10 3 (fun h => q13) (Tropic.fork q10 4 (fun h => q15) fun h => q5 - q6))) (Tropic.fork q10 8 (Tropic.fork q10 6 (fun h => q6) (Tropic.fork q10 7 (fun h => q5) fun h =>
                                         Tropic.Step.zero q10)) (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => q7) fun h => q11) (Tropic.fork q10 11 (fun h => (z.K0 + 2) * Slot.self t) fun h => Tropic.Op.sub q10 q12 q11))))
                                         (Tropic.fork q10 18 (Tropic.fork q10 15 (Tropic.fork q10 13 (fun h => Scale.R.val (rent c)) (Tropic.fork q10 14 (fun h => x * Slot.nu t) fun h => Scale.R.val (rent c) + x * Slot.nu t))
       (Tropic.fork q10 16 (fun h => Scale.R.val (index z t M)) (Tropic.fork q10 17 (fun h => Scale.R.val (rent c) + x * Slot.nu t + Scale.R.val (index z t M)) fun h => q5 - (Scale.R.val (rent c) + x * Slot.nu t + Scale.R.val
       (index z t M))))) (Tropic.fork q10 21 (Tropic.fork q10 19 (fun h => Scale.R.val (rent b)) (Tropic.fork q10 20 (fun h => Scale.R.val (rent b) + x * Slot.nu t) fun h => Scale.R.val (rent b) + x * Slot.nu t + Scale.R.val (index z t M)))
       (Tropic.fork q10 23 (Tropic.fork q10 22 (fun h => q6 - (Scale.R.val (rent b) + x * Slot.nu t + Scale.R.val (index z t M))) fun h => Scale.R.val (rent c) - Scale.R.val (rent b)) (Tropic.fork q10 24 (fun h => Scale.R.val
       (rent c) - Scale.R.val (rent b) - tax z t) fun h => Tropic.Op.sub q10 (max (Scale.R.val (rent c) - Scale.R.val (rent b) - tax z t) 0) (Scale.R.val (rent c) - Scale.R.val (rent b) - tax z t))))) }
     have q17 := Tropic.spot_intro q10 q16 8 (Tropic.Step.zero q10) 49 rfl rfl
     have q18 := Tropic.Lin.radd _ _ _ _ q17 _ _ (Tropic.spot_intro q10 q16 5 (q5 - q6) 49 rfl rfl) _ _ (Tropic.spot_intro q10 q16 9 q7 49 rfl rfl) (@Eq.refl (Hy ℝ) q7)
     have q19 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q10 q16 q11 _ (@Tropic.spot_intro q10 q16 10 q11 49 rfl rfl) _ _ (@Tropic.spot_intro q10 q16 11 _ 49 rfl rfl) q7 _ (Tropic.spot_intro q10 q16 9 q7 49 rfl rfl)
       (@Tropic.Op.subRow q10 q7 _))
     have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 _ _ (@Tropic.Lin.radd q10 _ _ _ (@Tropic.spot_intro q10 _ 5 _ 49 rfl rfl) q6 _ (@Tropic.spot_intro q10 _ 6 q6 49 rfl rfl) q5 _ (@Tropic.spot_intro q10 _ 7 q5 49 rfl rfl)
       (@Tropic.Op.subRow q10 q5 q6))) _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q16 _ _ (@Tropic.spot_intro q10 q16 12 _ 49 rfl rfl) q11 _ (@Tropic.spot_intro q10 q16 10 q11 49 rfl rfl) q12 _ (@Tropic.spot_intro q10 q16 2 q12 49 rfl rfl)
       (@Tropic.Op.subRow q10 q12 q11)) _ (@Tropic.Lin.rzNeg q10 q16 _ (@Tropic.Lin.radd q10 q16 q13 _ (@Tropic.spot_intro q10 q16 3 q13 49 rfl rfl) _ _ q17 q12 _ (@Tropic.spot_intro q10 q16 2 q12 49 rfl rfl) (@Tropic.Op.subRow q10 q12 _)))
     have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzPlus q10 q16 _ (@Tropic.Lin.radd q10 q16 _ _ (@Tropic.spot_intro q10 q16 13 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q10 q16 14 _ 49 rfl rfl) _ _
       (@Tropic.spot_intro q10 q16 15 _ 49 rfl rfl) rfl) _ (@Tropic.Lin.radd q10 q16 _ _ (@Tropic.spot_intro q10 q16 15 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q10 q16 16 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q10 q16 17 _ 49 rfl rfl) rfl))
     have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q16 _ (@Tropic.Lin.radd q10 q16 _ _ (@Tropic.spot_intro q10 q16 19 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q10 q16 14 _ 49 rfl rfl) _ _
       (@Tropic.spot_intro q10 q16 20 _ 49 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q10 q16 _ (@Tropic.Lin.radd q10 q16 _ _ (@Tropic.spot_intro q10 q16 20 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q10 q16 16 _ 49 rfl rfl) _ _
       (@Tropic.spot_intro q10 q16 21 _ 49 rfl rfl) rfl))
     have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q16 _ _ (@Tropic.spot_intro q10 q16 18 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q10 q16 17 _ 49 rfl rfl) q5 _ (@Tropic.spot_intro q10 q16 7 q5 49 rfl rfl)
       (@Tropic.Op.subRow q10 q5 _)) _ q23
     have q25 := Tropic.spot_intro q10 q16 23 (Scale.R.val (rent c) - Scale.R.val (rent b)) 49 rfl rfl
     have q26 := Tropic.spot_intro q10 q16 19 (Scale.R.val (rent b)) 49 rfl rfl
     have q27 := Tropic.spot_intro q10 q16 13 (Scale.R.val (rent c)) 49 rfl rfl
     have q28 := Tropic.Op.subRow q10 (Scale.R.val (rent c)) (Scale.R.val (rent b))
     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q16 _ (@Tropic.Lin.radd q10 q16 _ _ (@Tropic.spot_intro q10 q16 22 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q10 q16 21 _ 49 rfl rfl) q6 _
       (@Tropic.spot_intro q10 q16 6 q6 49 rfl rfl) (@Tropic.Op.subRow q10 q6 _))) _ (Tropic.Lin.radd _ _ _ _ q25 _ _ q26 _ _ q27 q28)
     have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q16 _ _ (@Tropic.spot_intro q10 q16 24 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q10 q16 11 _ 49 rfl rfl) _ _ q25 (@Tropic.Op.subRow q10 _ _)) _ (@Tropic.Lin.rzNeg q10 q16 _
       (@Tropic.Lin.radd q10 q16 _ _ (@Tropic.spot_intro q10 q16 25 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q10 q16 24 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q10 q16 0 _ 49 rfl rfl) (@Tropic.Op.subRow q10 _ _)))
     have q31 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q30)
     have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q20 _ q22) _ q31
     have q34 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q10 q16 _ (@Tropic.Lin.radd q10 q16 q13 _ (@Tropic.spot_intro q10 q16 3 q13 49 rfl rfl) _ _ q17 q12 _ (Tropic.spot_intro q10 q16 2 q12 49 rfl rfl)
       (@Tropic.Op.subRow q10 q12 _)))
     have q35 := Tropic.Lin.ofGood _ _ false q12 false _ _ q17 rfl
     have q41 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
     have q42 := @Iff.mp _ (¬Tropic.Cmp q10 q3 q15 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
     have q43 := Tropic.Step.cmp_link q10 (Scale.v q2.r) q15 q14 (And.left q41) (Tropic.Step.cmp_z _ _ _ _ q42)
     let q53 := Tropic.Step.two q10
     have q58 := Tropic.checked q10 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 3)) (Tropic.Pack.spot (Nat.pow 49 8))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 49 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.spot (Nat.pow 49 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 2)) 1))) 49 rfl rfl
     have q61 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 (Scale.v q2.r) q3)
     have q66 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q16 1 q14 49 rfl rfl) _ _ (Tropic.spot_intro q10 q16 4 q15 49 rfl rfl) q42 q43 _ (@Tropic.Mag.weak q10 q16 _ _ q15 _ (Tropic.spot_intro q10 q16 4 q15 49 rfl rfl) q14 _
       (Tropic.spot_intro q10 q16 1 q14 49 rfl rfl) (And.left q41) (Tropic.Step.cmp_z _ _ _ _ q42) (@Tropic.Mag.leftMark q10 _ _ q3 (@Tropic.Mag.rootMark q10 _))) (@Tropic.checked q10 q16 _ 49 rfl rfl)
     have q79 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q10 q16 25 _ 49 rfl rfl) (@Tropic.Op.maxX q10 _ _)
     have q92 := Tropic.spot_intro q10 q16 0 (max (Scale.R.val (rent c) - Scale.R.val (rent b) - tax z t) 0) 49 rfl rfl
     have q93 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q2.r) q14 (max (Scale.R.val (rent c) - Scale.R.val (rent b) - tax z t) 0)) (@Iff.refl _) (@rent_diameter t _ _ z i j c b)
     have q94 := Tropic.checked q10 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 3))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))))))) 49 rfl rfl
     have q97 := fun (q1 : ¬AlmostLE q3 q7 (tax z t)) => have q40 := (fun (q39 : ¬Tropic.Cmp q10 q3 q14 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q39) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q43 :);
       have q46 := (fun (q33 : ¬Tropic.Good q10 false false (Tropic.Op.sub q10 q12 q11)) => have q36 := (Tropic.Op.maxComp q10 q11 (Tropic.Step.zero q10) q33 :); have q37 := (Tropic.Lin.ofGood _ _ false q12 false _ _
       (Tropic.spot_intro q10 q16 3 q13 49 rfl rfl) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 8)) q35 (Tropic.Pack.spot (Nat.pow 49 3)) q37 :); (Tropic.Lin.finish q10 q16 false q12 false (Tropic.Pack.spot
       (Nat.pow 49 2)) (Tropic.spot_intro q10 q16 2 q12 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 3)) (Tropic.Pack.spot (Nat.pow 49 8))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 49 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.spot (Nat.pow 49 3)))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q38) 0 (@Tropic.checked q10 q16 _ 49 rfl rfl) q44 :) :);
       have q47 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q46) :); have q48 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q10 q16 12 _ 49 rfl rfl) q47 :); have q52 := (fun
       (q50 : Tropic.Good q10 false false q13) => Tropic.Lin.finish q10 q16 false q12 false (Tropic.Pack.spot (Nat.pow 49 2)) (Tropic.spot_intro q10 q16 2 q12 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 3)) (Tropic.Pack.spot (Nat.pow 49 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.spot (Nat.pow 49 3))))
       (@Tropic.Lin.plus q10 q16 _ q12 _ q34 _ (@Tropic.Lin.plus q10 q16 _ q12 _ q35 _ (@Tropic.Lin.ofGood q10 q16 _ q12 _ q13 _ (Tropic.spot_intro q10 q16 3 q13 49 rfl rfl) q50))) 0 (@Tropic.checked q10 q16 _ 49 rfl rfl) q44 :);
       have q60 := (fun (q55 : ¬Tropic.Cmp q10 q53 q12 q13) => have q56 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q16 3 q13 49 rfl rfl) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 49 8)) q35 (Tropic.Pack.spot (Nat.pow 49 3)) q56 :); (Tropic.Lin.finish q10 q16 false q12 false (Tropic.Pack.spot (Nat.pow 49 2)) (Tropic.spot_intro q10 q16 2 q12 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 3)) (Tropic.Pack.spot (Nat.pow 49 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.spot
       (Nat.pow 49 3)))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q57) 0 q58 q44 :) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q16 2 q12 49 rfl rfl) _ _ (Tropic.spot_intro q10 q16 3 q13 49 rfl rfl)
       (Classical.byContradiction q60) q44 q61 :); have q68 := (fun (q49 : Tropic.Promo q10 true q13 (q5 - (Scale.R.val (rent c) + x * Slot.nu t + Scale.R.val (index z t M)))) => have q54 := (Tropic.Step.cmp_link _ q53 _ _
       (@Tropic.Step.promo_cmp q10 q13 _ _ q49) q52 :); have q63 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q16 _ q53 q13 _ (Tropic.spot_intro q10 q16 3 q13 49 rfl rfl) _ _ (@Tropic.spot_intro q10 q16 18 _ 49 rfl rfl)
       (@Tropic.Step.promo_cmp q10 q13 _ _ q49) q52 (@Tropic.Mag.twoMark q10 _)) _ q62 :); have q64 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q16 _ q3 q14 _ (Tropic.spot_intro q10 q16 1 q14 49 rfl rfl) q12 _
       (Tropic.spot_intro q10 q16 2 q12 49 rfl rfl) (Classical.byContradiction q40) q43 (@Tropic.Mag.rightMark q10 _ _ q3 (@Tropic.Mag.rootMark q10 _))) _ q63 :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q10 q16 18 _ 49 rfl rfl) _ _ (Tropic.spot_intro q10 q16 1 q14 49 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) u) q54 _ q64 (@Tropic.checked q10 q16 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q65 q66) :) :); have q69 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q10 q16 18 _ 49 rfl rfl) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 49 12))) q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 18))) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q32) _ q70 :); have q76 := (fun (q72 : Tropic.Promo q10 false q13
       (q6 - (Scale.R.val (rent b) + x * Slot.nu t + Scale.R.val (index z t M)))) => have q73 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q16 _ q3 q14 _ (Tropic.spot_intro q10 q16 1 q14 49 rfl rfl) q12 _
       (Tropic.spot_intro q10 q16 2 q12 49 rfl rfl) (Classical.byContradiction q40) q43 (@Tropic.Mag.rightMark q10 _ _ q3 (@Tropic.Mag.rootMark q10 _))) _ (@Tropic.Mag.plus q10 q16 _ _ (@Tropic.Mag.weak q10 q16 _ q53 q13 _
       (Tropic.spot_intro q10 q16 3 q13 49 rfl rfl) _ _ (@Tropic.spot_intro q10 q16 22 _ 49 rfl rfl) (@Tropic.Step.promo_cmp q10 q13 _ _ q72) q52 q61) _ q62) :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q10 q16 22 _ 49 rfl rfl) _ _ (Tropic.spot_intro q10 q16 1 q14 49 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) v) (@Tropic.Step.cmp_link q10 q53 q13 _ (@Tropic.Step.promo_cmp q10 q13 _ _ q72) q52) _ q73
       (@Tropic.checked q10 q16 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q74 q66) :) :); have q77 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q10 q16 22 _ 49 rfl rfl) q76 :); have q87 := (fun
       (q82 : Tropic.Good q10 true true q13) => have q83 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxY q10 q11 (Tropic.Step.zero q10)) q82 :); have q84 := (Tropic.Lin.ofGood _ _ false q12 false _ _
       (Tropic.spot_intro q10 q16 3 q13 49 rfl rfl) q83 :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 8)) q35 (Tropic.Pack.spot (Nat.pow 49 3)) q84 :); (Tropic.Lin.finish q10 q16 false q12 false (Tropic.Pack.spot
       (Nat.pow 49 2)) (Tropic.spot_intro q10 q16 2 q12 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 3)) (Tropic.Pack.spot (Nat.pow 49 8))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 49 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.spot (Nat.pow 49 3)))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q85) 0 q58 q44 :) :); have q89 := (fun (q8 : ¬Tropic.Promo q10 true q13
       (max (Scale.R.val (rent c) - Scale.R.val (rent b) - tax z t) 0)) => have q78 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q10 q16 0 _ 49 rfl rfl) q8 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 49 0))) q78 (Tropic.Pack.spot (Nat.pow 49 25)) q79 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 22)) q77 _ q80 :); (Tropic.Lin.finish q10 q16 true q13 true (Tropic.Pack.spot
       (Nat.pow 49 3)) (@Tropic.spot_intro q10 _ 3 q13 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 49 5)) (Tropic.Pack.spot (Nat.pow 49 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.spot (Nat.pow 49 5)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 10)) (Tropic.Pack.spot (Nat.pow 49 11))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 49 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 12)) (Tropic.Pack.spot (Nat.pow 49 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 3)) (Tropic.Pack.spot (Nat.pow 49 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.Pack.spot (Nat.pow 49 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 15)) (Tropic.Pack.spot (Nat.pow 49 16)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 17))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 18)) (Tropic.Pack.spot (Nat.pow 49 17))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 49 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 19)) (Tropic.Pack.spot (Nat.pow 49 14))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 49 20))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 20)) (Tropic.Pack.spot (Nat.pow 49 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 21))))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 22)) (Tropic.Pack.spot (Nat.pow 49 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 49 23)) (Tropic.Pack.spot (Nat.pow 49 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 24)) (Tropic.Pack.spot
       (Nat.pow 49 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 23)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 25)) (Tropic.Pack.spot (Nat.pow 49 24))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 49 0))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 18))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 22)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0))) (Tropic.Pack.spot (Nat.pow 49 25))))) (Tropic.Lin.plus _ _ _ _ _ q71 _ q81) 0 (@Tropic.checked q10 q16 _ 49 rfl rfl) q87 :) :); have q90 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q89) :); have q91 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q16 _ q3 q14 _ (Tropic.spot_intro q10 q16 1 q14 49 rfl rfl) q12 _ (Tropic.spot_intro q10 q16 2 q12 49 rfl rfl)
       (Classical.byContradiction q40) q43 (@Tropic.Mag.rightMark q10 _ _ q3 (@Tropic.Mag.rootMark q10 _))) _ (@Tropic.Mag.plus q10 q16 _ _ (@Tropic.Mag.weak q10 q16 _ q53 q13 _ (Tropic.spot_intro q10 q16 3 q13 49 rfl rfl) _ _
       (@Tropic.spot_intro q10 q16 0 _ 49 rfl rfl) q90 q52 q61) _ q62) :); have q95 := (Tropic.Mag.forceOut _ _ _ _ _ _ q92 _ _ (Tropic.spot_intro q10 q16 1 q14 49 rfl rfl) q93 (Tropic.Step.cmp_link _ q53 _ _ q90 q52) _ q91 q94 :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q95 q66) :)
     exact Classical.byContradiction q97)
  simpa only [Hom.id_comp,zero_add] using h.comp (a.arrow_res c ht hm).bill

open Terrace

theorem slot_res (hs : z.Live s) (ht : t ≤ s) (hx : z.u.Mod x) (hm : z.Worn M) :
    (z.slot s x M).Budget z.u (z.slot t x M) (z.res s t) (z.tax t) := by
  rw [z.slot_eq hs,z.slot_eq (hs.mono ht)]
  generalize_proofs a b
  revert a b
  rw [widen_at z s hx,widen_at z t hx]
  intro a b; exact a.res_between b ht hm

end Station
end OAI.NumberTheory.RankCircuits.Square
