-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Reel
public import OAI.NumberTheory.EllipticRank.Flux.Menu

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

namespace Mix

/-- Arity for one round (fits any single-menu delivery). -/
abbrev Pad := HFin (EjN 6)
/-- Index set for rounds we stack into `Big`. -/
abbrev Round := HFin (EjN 10)

instance : z.G.Small Pad := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qi1 _ _
                                                  let q2 : (Hy ℝ) := hnatCast (EjN 6)
                                                  have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 50 rfl)
                                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                  let q6 := Tropic.Step.one q5
                                                  have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 6) (Ej 50) q6) (@Iff.refl _) q3
                                                  have q8 := Tropic.Step.cmp_link q5 (Scale.v z.G) (Ej 50) q6 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                  have q9 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 6))) (Tropic.fork q5 3
                                                    (fun h => Ej 6) (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 6))) }) 0 q6 9 rfl rfl
                                                  have q10 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v z.G) (Ej 6)) _ (Tropic.Mag.ofOne _ _ _ q9)
                                                  have q11 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 6))) (Tropic.fork q5 3
                                                    (fun h => Ej 6) (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 6))) }) 2 (Tropic.Step.cost q5 (Ej 6)) 9 rfl rfl
                                                  have q12 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v z.G) (Ej 6))
                                                  have q13 := Tropic.Mag.marked _ _ _ _ _ q11 (Tropic.Mag.rightMark _ _ _ _ q12)
                                                  have q14 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 6 rfl)
                                                  have q15 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 6) q6) (@Iff.refl _) q14
                                                  let q16 := Tropic.Step.two q5
                                                  have q17 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 6))) (Tropic.fork q5 3
                                                    (fun h => Ej 6) (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 6))) }) 3 (Ej 6) 9 rfl rfl
                                                  have q18 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v z.G) (Ej 6))
                                                  have q19 := Tropic.Mag.weak _ _ _ q16 _ _ q17 _ _ q11 (Tropic.Step.cost_lb q5 (Ej 6)) (Tropic.Step.cmp_z _ _ _ _ q15) q18
                                                  have q21 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 6))) (Tropic.fork q5 3
                                                    (fun h => Ej 6) (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 6))) }) 5 (Tropic.Op.sub q5 q2 (Ej 6)) 9 rfl rfl
                                                  have q22 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@EjN_cast _))
                                                  have q33 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 6))) (Tropic.fork q5 3
                                                    (fun h => Ej 6) (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 6))) }) 1 q2 9 rfl rfl
                                                  have q34 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 6))) (Tropic.fork q5 3
                                                    (fun h => Ej 6) (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 6))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                  have q37 := fun (q1 : ¬Scale.Mod z.G q2) => have q27 := (fun (q25 : Tropic.Good q5 true true q2) => have q26 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (EjN 6)) q25 :);
                                                    (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q6 q1 q26 :) :); have q29 := (fun (q20 : ¬Tropic.Promo q5 true q2 (Ej 6)) => have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 9 3))) (@Tropic.Lin.ofNotPromo q5 _ q2 _ _ _ q17 q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q21 q22) :);
                                                    have q24 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) _ _ q17 q2 _
                                                    (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q23 :); (Tropic.Lin.finish q5
                                                    ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 6))) (Tropic.fork q5 3 (fun h => Ej 6)
                                                    (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 6))) }) true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) q24 0 (@Tropic.checked q5 _ _ 9 rfl rfl) q27 :) :);
                                                    have q30 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q29) :); have q31 := (Tropic.Mag.weak _ _ _ q16 _ _ (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) _ _ q17 q30
                                                    (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q6 q1) q18 :); have q32 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q10 _ q13) _ (Tropic.Mag.plus _ _ _ _ q19 _ q31) :);
                                                    have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q33 q1 q8 _ q32 q34 :); have q36 := (Tropic.Mag.joinOut _ _ _ _ q35 (@Tropic.Mag.forceOut q5 _ _ _ q6 _ q9 _ _
                                                    (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) q7 q8 _ (@Tropic.Mag.weak q5 _ _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) q6 _ q9 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                    (@Tropic.Mag.leftMark q5 _ _ _ q12)) (@Tropic.checked q5 _ _ 9 rfl rfl)) :); (Tropic.Mag.finish _ _ q36 :)
                                                  exact Classical.byContradiction q37))
instance : z.G.Small Round := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qi1 _ _
                                                    let q2 : (Hy ℝ) := hnatCast (EjN 10)
                                                    have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 10) 50 rfl)
                                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                    let q6 := Tropic.Step.one q5
                                                    have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 10) (Ej 50) q6) (@Iff.refl _) q3
                                                    have q8 := Tropic.Step.cmp_link q5 (Scale.v z.G) (Ej 50) q6 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                    have q9 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 10)))
                                                                                         (Tropic.fork q5 3 (fun h => Ej 10) (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 10))) }) 0 q6 9 rfl rfl
                                                    have q10 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v z.G) (Ej 10)) _ (Tropic.Mag.ofOne _ _ _ q9)
                                                    have q11 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 10)))
                                                                                          (Tropic.fork q5 3 (fun h => Ej 10) (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 10))) }) 2 (Tropic.Step.cost q5
                                                      (Ej 10)) 9 rfl rfl
                                                    have q12 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v z.G) (Ej 10))
                                                    have q13 := Tropic.Mag.marked _ _ _ _ _ q11 (Tropic.Mag.rightMark _ _ _ _ q12)
                                                    have q14 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 10 rfl)
                                                    have q15 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 10) q6) (@Iff.refl _) q14
                                                    let q16 := Tropic.Step.two q5
                                                    have q17 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 10)))
                                                                                          (Tropic.fork q5 3 (fun h => Ej 10) (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 10))) }) 3 (Ej 10) 9 rfl rfl
                                                    have q18 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v z.G) (Ej 10))
                                                    have q19 := Tropic.Mag.weak _ _ _ q16 _ _ q17 _ _ q11 (Tropic.Step.cost_lb q5 (Ej 10)) (Tropic.Step.cmp_z _ _ _ _ q15) q18
                                                    have q21 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 10)))
                                                                                          (Tropic.fork q5 3 (fun h => Ej 10) (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 10))) }) 5 (Tropic.Op.sub q5 q2
                                                      (Ej 10)) 9 rfl rfl
                                                    have q22 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@EjN_cast _))
                                                    have q33 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 10)))
                                                                                          (Tropic.fork q5 3 (fun h => Ej 10) (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 10))) }) 1 q2 9 rfl rfl
                                                    have q34 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 10))) (Tropic.fork q5 3
                                                      (fun h => Ej 10) (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 10))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                    have q37 := fun (q1 : ¬Scale.Mod z.G q2) => have q27 := (fun (q25 : Tropic.Good q5 true true q2) => have q26 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (EjN 10)) q25 :);
                                                      (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q6 q1 q26 :) :); have q29 := (fun (q20 : ¬Tropic.Promo q5 true q2 (Ej 10)) => have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 9 3))) (@Tropic.Lin.ofNotPromo q5 _ q2 _ _ _ q17 q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q21 q22) :);
                                                      have q24 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) _ _ q17 q2 _
                                                      (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q23 :); (Tropic.Lin.finish q5
                                                      ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 10))) (Tropic.fork q5 3 (fun h => Ej 10)
                                                      (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 10))) }) true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) q24 0 (@Tropic.checked q5 _ _ 9 rfl rfl) q27 :) :);
                                                      have q30 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q29) :); have q31 := (Tropic.Mag.weak _ _ _ q16 _ _ (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) _ _ q17 q30
                                                      (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q6 q1) q18 :); have q32 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q10 _ q13) _ (Tropic.Mag.plus _ _ _ _ q19 _ q31) :);
                                                      have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q33 q1 q8 _ q32 q34 :); have q36 := (Tropic.Mag.joinOut _ _ _ _ q35 (@Tropic.Mag.forceOut q5 _ _ _ q6 _ q9 _ _
                                                      (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) q7 q8 _ (@Tropic.Mag.weak q5 _ _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) q6 _ q9 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                      (@Tropic.Mag.leftMark q5 _ _ _ q12)) (@Tropic.checked q5 _ _ 9 rfl rfl)) :); (Tropic.Mag.finish _ _ q36 :)
                                                    exact Classical.byContradiction q37))

theorem pad_room (I : NSA.Obj.{0}) [compileScale.Small I] : hcard I ≤ hcard Pad := by
  rw [Pad,hcard_hFin, ← hnatCast_le (α:=ℝ)]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.one q4
   have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 5) q5) (@Iff.refl _) q2
   have q7 := Tropic.Step.cmp_link q4 (Scale.v compileScale) (Ej 5) q5 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
   let q9 := Tropic.Step.two q4
   let q10 := Q 510000000
   have q11 := Tropic.Op.subRow q4 (hnatCast (hcard I)) (hnatCast (EjN 6))
   let q12 := Tropic.Step.cost q4 (Scale.v compileScale)
   have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q14 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q12) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v compileScale)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Ej 6)
                                      fun h => hnatCast (hcard I)) (Tropic.fork q4 5 (fun h => q10) fun h => Tropic.Op.sub q4 (hnatCast (hcard I)) (hnatCast (EjN 6))))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => hnatCast (EjN 6))
     (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (hnatCast (EjN 6)) (Ej 6)) fun h => Tropic.Op.sub q4 (Ej 0) (Ej 6))) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Ej 0) fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 12 (fun h =>
     2) fun h => Tropic.Op.sub q4 2 (Scale.v compileScale)))) }
   have q15 := Tropic.spot_intro q4 q14 6 (Tropic.Op.sub q4 (hnatCast (hcard I)) (hnatCast (EjN 6))) 19 rfl rfl
   have q16 := Tropic.spot_intro q4 q14 7 (hnatCast (EjN 6)) 19 rfl rfl
   have q17 := Tropic.spot_intro q4 q14 4 (hnatCast (hcard I)) 19 rfl rfl
   have q18 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 q11)
   have q19 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 8 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q14 3 _ 19 rfl rfl) _ _ q16 (@Tropic.Op.subRow q4 _ _))
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 9 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q14 3 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q14 10 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _
     (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 11 _ 19 rfl rfl) q10 _ (@Tropic.spot_intro q4 q14 5 q10 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q14 10 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ q10)))
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19) _ q20
   have q28 := Tropic.spot_intro q4 q14 8 (Tropic.Op.sub q4 (hnatCast (EjN 6)) (Ej 6)) 19 rfl rfl
   have q29 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (hnatCast (EjN 6)) (Ej 6))) (Tropic.Op.eqSub q4 (hnatCast (EjN 6)) (Ej 6)) (EjN_cast 6)
   have q30 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q28 (Tropic.Step.of_zero _ _ false q29)
   have q31 := Tropic.spot_intro q4 q14 9 (Tropic.Op.sub q4 (Ej 0) (Ej 6)) 19 rfl rfl
   have q32 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) (Ej 6))) (Tropic.Op.leSub q4 (Ej 0) (Ej 6)) (@And.left _ _ (@Ej_trigger _))
   have q33 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q10)) (Tropic.Op.eqSub q4 (Ej 0) q10) (And.left (And.right (Ej_trigger 0)))
   have q34 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q4 q14 11 _ 19 rfl rfl) (Tropic.Step.of_zero _ _ false q33)
   have q35 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q31 q32) (Tropic.Pack.spot (Nat.pow 19 11)) q34
   have q36 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 8)) q30 _ q35
   have q41 := fun (q39 : Tropic.Good q4 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q4 true true q10) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q10) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q10 true q39)
   have q43 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q14 1 q5 19 rfl rfl)
   have q44 := Tropic.Mag.ofUnit _ _ (Ej 5) _ (Tropic.Mag.negUnit _ _ _ q43)
   have q45 := Tropic.spot_intro q4 q14 2 (Scale.v compileScale) 19 rfl rfl
   have q47 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q43)
   have q50 := fun (q48 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q48)
   have q55 := @Iff.mp _ (¬Tropic.Cmp q4 q9 q10 q5) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q56 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))) 19 rfl rfl
   have q61 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 q14 _ (@Tropic.Lin.rscale q4 q14 _ _ (@Tropic.spot_intro q4 q14 12 _ 19 rfl rfl) q5 _ (Tropic.spot_intro q4 q14 1 q5 19 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _
     (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 13 _ 19 rfl rfl) _ _ q45 _ _ (@Tropic.spot_intro q4 q14 12 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
   have q62 := Tropic.spot_intro q4 q14 13 (Tropic.Op.sub q4 2 (Scale.v compileScale)) 19 rfl rfl
   have q63 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v compileScale))) (Tropic.Op.leSub q4 2 (Scale.v compileScale)) (Scale.two_le (EjS 5))
   have q66 := fun (q60 : ¬Tropic.Promo q4 true q5 (Scale.v compileScale)) => have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q45 q60) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q62 q63) :); (Tropic.Lin.finish q4 q14 true q5 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q4 q14 1 q5 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                           (Nat.pow 19 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 19 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 19 13))))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q64) 1 (@Tropic.checked q4 q14 _ 19 rfl rfl) (Tropic.Step.pos_one q4) :)
   have q67 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q66)
   have q68 := Tropic.Mag.weak _ _ _ _ _ _ q45 _ _ (Tropic.spot_intro q4 q14 1 q5 19 rfl rfl) (@And.left _ _ (@EjS_cmp _)) (Tropic.Step.cmp_link _ q9 _ _ q67 q7) (Tropic.Mag.rootMark q4 (Ej 5))
   have q75 := fun (q73 : ¬Tropic.Promo q4 true q10 (Ej 6)) => Tropic.Lin.finish q4 q14 true q10 true (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro q4 q14 5 q10 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))
     (Tropic.Pack.spot (Nat.pow 19 11)))) (@Tropic.Lin.plus q4 q14 _ q10 _ (@Tropic.Lin.plus q4 q14 _ q10 _ (@Tropic.Lin.ofZero q4 q14 _ q10 _ q20) _ (@Tropic.Lin.ofNotPromo q4 q14 q10 _ _ _ (Tropic.spot_intro q4 q14 3
     (Ej 6) 19 rfl rfl) q73)) _ q35) 0 (@Tropic.checked q4 q14 _ 19 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q10) (@And.left _ _ (@Q_large _)))
   have q76 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q75)
   have q78 := Tropic.Lin.ofGood _ _ _ (Ej 6) _ _ _ q28 (Tropic.Step.of_zero _ _ false q29)
   have q81 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 3))) 1))) 19 rfl rfl
   have q84 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 6 rfl)
   have q85 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 5) (Ej 6) q5) (@Iff.refl _) q84
   have q87 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))))) 19 rfl rfl
   have q89 := fun (q1 : ¬LE.le (α := Hy ℝ) (hnatCast (hcard I)) (hnatCast (EjN (OfNat.ofNat (nat_lit 6))))) => have q24 := (fun (q22 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (hnatCast (hcard I)) (hnatCast (EjN 6)))) => q1
     (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _) (@Tropic.Step.sign_cover q4 _ q22)) :); have q25 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q15 (Classical.byContradiction q24) :); have q38 := (fun (q8 : ¬Tropic.Cmp q4 q9 q10 (hnatCast
     (hcard I))) => have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q8) (Tropic.Pack.spot (Nat.pow 19 6)) q25 :); have q27 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q10 _ q21) _ q26 :); (Tropic.Lin.finish q4 q14 true q10 true (Tropic.Pack.spot (Nat.pow 19 5)) (@Tropic.spot_intro q4 _ 5 q10 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9))
     (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 11))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q36) 0 (@Tropic.checked q4 q14 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q10) (@And.left _ _ (@Q_large _))) :) :);
     have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q41 :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 5 q10 19 rfl rfl) _ _ q17 (Classical.byContradiction q38) q41
     (Tropic.Mag.rootMark q4 q9) :); have q58 := (fun (q46 : Tropic.Cmp q4 q9 q12 q5) => have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0 q12 19 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q5 19 rfl rfl) q46 q50
     (Tropic.Mag.rootMark q4 q9) :); have q52 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q14 0 q12 19 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q47 _ q51) (@Tropic.checked q4 q14 _ 19 rfl rfl) :);
     have q53 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q4 q14 1 q5 19 rfl rfl) (@Scale.small_mod _ _ qi1) q42 q52 :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 1 q5 19 rfl rfl) _ _
     (Tropic.spot_intro q4 q14 5 q10 19 rfl rfl) q55 q7 _ (Tropic.Mag.plus _ _ _ _ q53 _ q54) q56 :); (Tropic.Mag.finish _ _ q57 :) :); have q59 := (Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q4 q14 0 q12 19 rfl rfl) _ _ q45
     (Tropic.Step.cost_ub _ _ q58) q50 (Tropic.Mag.twoMark q4 (Ej 5)) :); have q69 := (Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.plus _ _ _ _ q59 _ q68) :); have q70 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q4 q14 0 q12 19 rfl rfl) _ q69 (@Tropic.checked q4 q14 _ 19 rfl rfl) :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q4 q14 1 q5 19 rfl rfl) (@Scale.small_mod _ _ qi1) q42 q70 :);
     have q77 := (Tropic.Lin.ofGood _ _ _ (Ej 6) _ _ _ q15 (Classical.byContradiction q24) :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 6)) q77 (Tropic.Pack.spot (Nat.pow 19 8)) q78 :); have q83 := (fun
     (q72 : ¬Tropic.Cmp q4 q9 (Ej 6) (hnatCast (hcard I))) => have q80 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q14 _ _ _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q72) :); (Tropic.Lin.finish q4 q14 true (Ej 6) true (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q4 q14 3 (Ej 6) 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6))
     (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q79) 0 q81 q76 :) :); have q86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 3 (Ej 6) 19 rfl rfl) _ _ q17 (Classical.byContradiction q83)
     (Tropic.Step.cmp_z _ _ _ _ q85) (Tropic.Mag.twoMark q4 (Ej 5)) :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 1 q5 19 rfl rfl) _ _ (Tropic.spot_intro q4 q14 3 (Ej 6) 19 rfl rfl) q85 q7 _
     (Tropic.Mag.plus _ _ _ _ q71 _ q86) q87 :); (Tropic.Mag.finish _ _ q88 :)
   exact Classical.byContradiction q89)

theorem round_room : hcard Round * hcard Pad ≤ hcard Big := by
  rw [Round,Pad,Big,hcard_hFin,hcard_hFin,hcard_hFin,← hnatCast_le (α:=ℝ),hnatCast_mul]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (EjN 10)
   let q3 : (Hy ℝ) := hnatCast (EjN 6)
   let q4 := q2 * q3
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   have q9 := fun (q5 : Tropic.Good q7 false false (Tropic.Step.one q7)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
   let q11 := Tropic.Step.two q7
   let q12 := Ej 12
   let q13 := Tropic.Op.sub q7 (Ej 0) q12
   let q14 := Ej 10
   let q15 := Q 510000000
   let q16 : (Tropic.Basis q7) := { base := 21, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Step.one q7) fun h => q12) (Tropic.fork q7 2 (fun h => q2) fun h => q3)) (Tropic.fork q7 5
                                      (Tropic.fork q7 4 (fun h => q4) fun h => Tropic.Step.cost q7 q14) (Tropic.fork q7 6 (fun h => q14) (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 (Ej 6)) fun h => Ej 6)))) (Tropic.fork q7 13
     (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q13) fun h => Tropic.Op.sub q7 q4 (hnatCast (EjN 12))) (Tropic.fork q7 11 (fun h => hnatCast (EjN 12)) (Tropic.fork q7 12 (fun h => Tropic.Op.sub q7 (hnatCast (EjN 12)) q12) fun h =>
     Tropic.Op.sub q7 (Ej 0) q15))) (Tropic.fork q7 15 (Tropic.fork q7 14 (fun h => q15) fun h => Ej 0) (Tropic.fork q7 16 (fun h => Tropic.Op.sub q7 (Ej 0) q14) (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 q2 q14) fun h =>
     Tropic.Op.sub q7 q3 (Ej 6))))) }
   have q17 := Tropic.spot_intro q7 q16 10 (Tropic.Op.sub q7 q4 (hnatCast (EjN 12))) 21 rfl rfl
   have q18 := Tropic.spot_intro q7 q16 11 (hnatCast (EjN 12)) 21 rfl rfl
   have q19 := Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ (Tropic.spot_intro q7 q16 4 q4 21 rfl rfl) (Tropic.Op.subRow q7 q4 (hnatCast (EjN 12)))
   have q20 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 12 _ 21 rfl rfl) q12 _ (@Tropic.spot_intro q7 q16 1 q12 21 rfl rfl) _ _ q18 (@Tropic.Op.subRow q7 _ q12))
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q20
   have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q16 9 q13 21 rfl rfl) _ _ (Tropic.spot_intro q7 q16 1 q12 21 rfl rfl) _ _ (Tropic.spot_intro q7 q16 15 (Ej 0) 21 rfl rfl) (Tropic.Op.subRow q7 (Ej 0) q12)
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 13 _ 21 rfl rfl) q15 _ (@Tropic.spot_intro q7 q16 14 q15 21 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 15 _ 21 rfl rfl)
     (@Tropic.Op.subRow q7 _ q15))) _ q22
   have q24 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23)
   have q31 := Tropic.spot_intro q7 q16 12 (Tropic.Op.sub q7 (hnatCast (EjN 12)) q12) 21 rfl rfl
   have q32 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q12) (@EjN_cast _))
   have q35 := fun (q33 : ¬Tropic.Good q7 true false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q7 true true q15) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q15) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q33)
   have q36 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q7 q16 14 q15 21 rfl rfl) (Classical.byContradiction q35)
   have q37 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 (Ej 0) q15)) (Tropic.Op.eqSub q7 (Ej 0) q15) (And.left (And.right (Ej_trigger 0)))
   have q38 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q7 q16 13 _ 21 rfl rfl) (Tropic.Step.of_zero _ _ false q37)
   have q39 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 14)) q36 (Tropic.Pack.spot (Nat.pow 21 13)) q38
   have q40 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q31 q32) _ q39
   have q44 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzPlus q7 q16 _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 13 _ 21 rfl rfl) q15 _ (Tropic.spot_intro q7 q16 14 q15 21 rfl rfl) _ _ (Tropic.spot_intro q7 q16 15
     (Ej 0) 21 rfl rfl) (@Tropic.Op.subRow q7 _ q15)) _ (@Tropic.Lin.rzNeg q7 q16 _ q22))
   have q46 := Tropic.spot_intro q7 q16 0 (Tropic.Step.one q7) 21 rfl rfl
   have q47 := Tropic.Mag.ofUnit _ _ q14 _ (Tropic.Mag.ofOne _ _ _ q46)
   have q48 := Tropic.spot_intro q7 q16 5 (Tropic.Step.cost q7 q14) 21 rfl rfl
   have q49 := Tropic.Mag.marked _ _ _ _ _ q48 (Tropic.Mag.rootMark q7 q14)
   have q50 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 10 rfl)
   have q51 := @Iff.mp _ (¬Tropic.Cmp q7 (Ej 6) q14 (Tropic.Step.one q7)) (@Iff.refl _) q50
   have q52 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q7 q16 6 q14 21 rfl rfl) _ _ q48 (Tropic.Step.cost_lb q7 q14) (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.twoMark q7 q14)
   have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 16 _ 21 rfl rfl) q14 _ (Tropic.spot_intro q7 q16 6 q14 21 rfl rfl) _ _ (Tropic.spot_intro q7 q16 15 (Ej 0) 21 rfl rfl)
     (@Tropic.Op.subRow q7 _ q14)) _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 13 _ 21 rfl rfl) q15 _ (Tropic.spot_intro q7 q16 14 q15 21 rfl rfl) _ _ (Tropic.spot_intro q7 q16 15 (Ej 0) 21 rfl rfl)
     (@Tropic.Op.subRow q7 _ q15)))
   have q57 := Tropic.spot_intro q7 q16 16 (Tropic.Op.sub q7 (Ej 0) q14) 21 rfl rfl
   have q58 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Ej 0) q14)) (Tropic.Op.leSub q7 (Ej 0) q14) (@And.left _ _ (@Ej_trigger _))
   have q59 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q57 q58) (Tropic.Pack.spot (Nat.pow 21 13)) (@Tropic.Lin.ofGood q7 q16 _ q15 _ _ _
     (@Tropic.spot_intro q7 q16 13 _ 21 rfl rfl) (Tropic.Step.of_zero _ _ false q37))
   have q61 := fun (q53 : ¬Tropic.Promo q7 true q15 q14) => have q55 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q16 6 q14 21 rfl rfl) q53 :); have q56 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q54)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) q55 :); (Tropic.Lin.finish q7 q16 true q15 true (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.spot_intro q7 q16 14 q15 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 16)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))))
                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 21 15)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.spot
                                                                     (Nat.pow 21 13)))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q59) 0 (@Tropic.checked q7 q16 _ 21 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q15) (@And.left _ _
     (@Q_large _))) :)
   have q62 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q61)
   have q65 := fun (q63 : Tropic.Good q7 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q7 true true q15) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q15) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q15 true q63)
   have q66 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q7 q16 14 q15 21 rfl rfl) _ _ (Tropic.spot_intro q7 q16 6 q14 21 rfl rfl) q62 q65 (Tropic.Mag.twoMark q7 q14)
   have q67 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 10) 12 rfl)
   have q68 := @Iff.mp _ (¬Tropic.Cmp q7 q14 q12 (Tropic.Step.one q7)) (@Iff.refl _) q67
   have q72 := Tropic.checked q7 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))))))) 21 rfl rfl
   have q74 := fun (q45 : Tropic.Cmp q7 q11 q12 q15) => have q69 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 1 q12 21 rfl rfl) _ _ (Tropic.spot_intro q7 q16 14 q15 21 rfl rfl) q45 (Tropic.Step.cmp_z _ _ _ _ q68)
     (Tropic.Mag.twoMark q7 q14) :); have q70 := (Tropic.Mag.plus _ _ _ _ q52 _ (Tropic.Mag.plus _ _ _ _ q66 _ q69) :); have q71 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q47 _ q49) _ q70 :);
     have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ (Tropic.spot_intro q7 q16 1 q12 21 rfl rfl) q68 q9 _ q71 q72 :); (Tropic.Mag.finish _ _ q73 :)
   have q75 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q16 14 q15 21 rfl rfl) q74
   have q76 := Tropic.Lin.plus _ _ _ _ _ q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))) q75
   have q78 := Tropic.Lin.ofGood _ _ false q12 true _ _ (@Tropic.spot_intro q7 q16 13 _ 21 rfl rfl) q37
   have q81 := fun (q43 : ¬Tropic.Cmp q7 q11 q12 q13) => have q77 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q16 9 q13 21 rfl rfl) q43 :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 13))) q78 (Tropic.Pack.spot (Nat.pow 21 9)) q77 :); (Tropic.Lin.finish q7 q16 false q12 true (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.spot_intro q7 q16 1 q12 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 21 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 21 15)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13)))
                                                                        (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q79) 0 (@Tropic.checked q7 q16 _ 21 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q68) :)
   have q84 := fun (q42 : Tropic.Good q7 true false q13) => have q82 := (Tropic.Step.sign_zero _ _ q42 (@Iff.mp _ _ (@Tropic.Op.leSub q7 _ q12) (@And.left _ _ (@Ej_trigger _))) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) (Tropic.Step.cmp_z _ _ _ _ q68) q82 :)
   have q87 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) (Tropic.Step.cmp_z _ _ _ _ q68)
   have q92 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q16 _ q11 q14 _ (Tropic.spot_intro q7 q16 6 q14 21 rfl rfl) _ _ q48 (Tropic.Step.cost_lb q7 q14) (Tropic.Step.cmp_z _ _ _ _ q51) (@Tropic.Mag.twoMark q7 _)) _
     (@Tropic.Mag.marked q7 q16 _ _ _ (@Tropic.spot_intro q7 q16 7 _ 21 rfl rfl) (@Tropic.Mag.rightMark q7 _ q14 _ (@Tropic.Mag.rootMark q7 _)))
   have q93 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q16 _ q14 _ q48 (@Tropic.Mag.leftMark q7 _ q14 _ (@Tropic.Mag.rootMark q7 _))) _ q92
   have q94 := Tropic.spot_intro q7 q16 7 (Tropic.Step.cost q7 (Ej 6)) 21 rfl rfl
   have q95 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 6 rfl)
   have q96 := @Iff.mp _ (¬Tropic.Cmp q7 (Ej 0) (Ej 6) (Tropic.Step.one q7)) (@Iff.refl _) q95
   have q97 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q14 (Ej 6))
   have q98 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q7 q16 8 (Ej 6) 21 rfl rfl) _ _ q94 (Tropic.Step.cost_lb q7 (Ej 6)) (Tropic.Step.cmp_z _ _ _ _ q96) q97
   have q99 := Tropic.Mag.plus _ _ _ _ q98 _ (@Tropic.Mag.weak q7 q16 _ q11 q12 _ (Tropic.spot_intro q7 q16 1 q12 21 rfl rfl) q13 _ (Tropic.spot_intro q7 q16 9 q13 21 rfl rfl) (Classical.byContradiction q81)
     (Tropic.Step.cmp_z _ _ _ _ q68) q97)
   have q102 := Tropic.spot_intro q7 q16 17 (Tropic.Op.sub q7 q2 q14) 21 rfl rfl
   have q103 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q2 q14) (@EjN_cast _))
   have q118 := Tropic.spot_intro q7 q16 18 (Tropic.Op.sub q7 q3 (Ej 6)) 21 rfl rfl
   have q119 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q3 _) (@EjN_cast _))
   have q134 := Tropic.checked q7 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 5))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))))) 21 rfl rfl
   have q136 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q16 _ q14 _ q48 (@Tropic.Mag.leftMark q7 _ q14 _ (@Tropic.Mag.rootMark q7 _))) _ (@Tropic.Mag.weak q7 q16 _ q11 q14 _ (Tropic.spot_intro q7 q16 6 q14 21 rfl rfl) _ _ q48
     (Tropic.Step.cost_lb q7 q14) (Tropic.Step.cmp_z _ _ _ _ q51) q97)
   have q137 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q16 _ _ (Tropic.Mag.ofOne _ _ _ q46)) _ q136
   have q138 := Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ (Tropic.spot_intro q7 q16 6 q14 21 rfl rfl) q51 q9 _ q137 (@Tropic.checked q7 q16 _ 21 rfl rfl)
   have q140 := fun (q1 : ¬q4 ≤ hnatCast (EjN 12)) => have q28 := (fun (q26 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q4 (hnatCast (EjN 12)))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q4 _) (@Tropic.Step.sign_cover q7 _ q26)) :);
     have q29 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q17 (Classical.byContradiction q28) :); have q86 := (fun (q10 : ¬Tropic.Cmp q7 q11 q13 q4) => have q25 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q7 q16 4 q4 21 rfl rfl) q10 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) q25 (Tropic.Pack.spot (Nat.pow 21 10)) q29 :); have q41 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q24 _ q30) _ q40 :); (Tropic.Lin.finish q7 q16 true q13 false (Tropic.Pack.spot (Nat.pow 21 9)) (@Tropic.spot_intro q7 _ 9 q13 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 15)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.spot (Nat.pow 21 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 14)) (Tropic.Pack.spot (Nat.pow 21 13))))) q41 0 (@Tropic.checked q7 q16 _ 21 rfl rfl) q84 :) :); have q88 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q86) q87 :); have q89 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q7 q16 2 q2 21 rfl rfl) _ _ (Tropic.spot_intro q7 q16 3 q3 21 rfl rfl) _ _ (Tropic.spot_intro q7 q16 4 q4 21 rfl rfl) (@Eq.refl (Hy ℝ) q4) q88 :); have q90 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 q14
     (Ej 6)) _ q89 :); have q91 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 _ 21 rfl rfl))) _ q90 :); have q109 := (fun (q106 : Tropic.Good q7 true true q2) =>
     have q107 := (Tropic.Step.sign_zero q7 q2 (trop_hnatCast (EjN 10)) q106 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q86) q87 (Tropic.Step.prod_left q7 q2 q3 q4 rfl q107) :) :); have q111 := (fun
     (q100 : ¬Tropic.Cmp q7 q11 q2 q14) => have q101 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q16 6 q14 21 rfl rfl) q100 :); have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 6))) q101 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q102 q103) :); have q105 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q16 _ q2 _ (@Tropic.Lin.radd q7 q16 _ _
     (@Tropic.spot_intro q7 q16 17 _ 21 rfl rfl) q14 _ (Tropic.spot_intro q7 q16 6 q14 21 rfl rfl) q2 _ (Tropic.spot_intro q7 q16 2 q2 21 rfl rfl) (@Tropic.Op.subRow q7 q2 q14))) _ q104 :); (Tropic.Lin.finish q7 q16 true q2 true
     (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q7 q16 2 q2 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 17)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))))) q105 0 (@Tropic.checked q7 q16 _ 21 rfl rfl) q109 :) :);
     have q114 := (fun (q112 : Tropic.Good q7 false false q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q86) q87 (Tropic.Step.prod_left q7 q2 q3 q4 rfl q112) :); have q115 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q16 2 q2 21 rfl rfl) _ _ (Tropic.spot_intro q7 q16 6 q14 21 rfl rfl) (Classical.byContradiction q111) q114 q97 :); have q125 := (fun (q122 : Tropic.Good q7 true true q3) =>
     have q123 := (Tropic.Step.sign_zero q7 q3 (trop_hnatCast (EjN 6)) q122 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q86) q87 (Tropic.Step.prod_right q7 q2 q3 q4 rfl q123) :) :); have q127 := (fun
     (q116 : ¬Tropic.Cmp q7 q11 q3 (Ej 6)) => have q117 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q16 8 (Ej 6) 21 rfl rfl) q116 :); have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 8))) q117 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q118 q119) :); have q121 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q16 _ q3 _ (@Tropic.Lin.radd q7 q16 _ _
     (@Tropic.spot_intro q7 q16 18 _ 21 rfl rfl) _ _ (Tropic.spot_intro q7 q16 8 (Ej 6) 21 rfl rfl) q3 _ (Tropic.spot_intro q7 q16 3 q3 21 rfl rfl) (@Tropic.Op.subRow q7 q3 _))) _ q120 :); (Tropic.Lin.finish q7 q16 true q3 true
     (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.spot_intro q7 q16 3 q3 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 18)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18))))) q121 0 (@Tropic.checked q7 q16 _ 21 rfl rfl) q125 :) :);
     have q130 := (fun (q128 : Tropic.Good q7 false false q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q86) q87 (Tropic.Step.prod_right q7 q2 q3 q4 rfl q128) :); have q131 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q16 3 q3 21 rfl rfl) _ _ (Tropic.spot_intro q7 q16 8 (Ej 6) 21 rfl rfl) (Classical.byContradiction q127) q130 q97 :); have q132 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q16 _ q11 q13 _
     (Tropic.spot_intro q7 q16 9 q13 21 rfl rfl) q4 _ (Tropic.spot_intro q7 q16 4 q4 21 rfl rfl) (Classical.byContradiction q86) q87 q97) _ (Tropic.Mag.plus _ _ _ _ q115 _ q131) :); have q133 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q91 _ q93) _ (Tropic.Mag.plus _ _ _ _ q99 _ q132) :); have q135 := (Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ (Tropic.spot_intro q7 q16 1 q12 21 rfl rfl) q68 q9 _ q133 q134 :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q135 q138) :)
   exact Classical.byContradiction q140)

theorem count_size (p : Job m) : menuScale.Mod (hcard p.tests) :=
  p.ok.tests_small.2

instance (p : Job m) : Testable p.tests := Scale.Small.testable z.G _

variable {t : Template m.C} (d : Menu p) (x : p.Slip t I)

/-- Total pay over menu. -/
def sales := Scale.sum (fun i => x.pay (d i))

/-- Loss: maximum excess over targets for penalty, warning, width,
 total pay and absolute individual pay (legal slip). -/
def loss :=
  alarm (max (max x.pen (x.warn - tier z 15))
              (max (1 / tier z 7 - x.width) (sales d x + tier z 11)))
    (fun j => |x.pay j| - tier z 7)

theorem legal_loss : Legal (loss (t:=t) (p:=p) (I:=I)) := by unfold loss sales; exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (legal_alarm J_1) (Plot.app (Plot.app (Scale.legal_max J_1) (Plot.app
                                                               (Plot.app (Scale.legal_max J_1) (Plot.app (Slip.legal_pen J_1) ‹Plot x_1›)) (Plot.app (Plot.app (Scale.legal_sub J_1) (Plot.app (Slip.legal_warn J_1) ‹Plot x_1›)) (legal_auto
                                                               (tier z 15) J_1)))) (Plot.app (Plot.app (Scale.legal_max J_1) (Plot.app (Plot.app (Scale.legal_sub J_1) (legal_auto (1 / tier z 7) J_1)) (Plot.app
                                                               (Slip.legal_width J_1) ‹Plot x_1›))) (Plot.app (Plot.app (Scale.legal_add J_1) (Plot.app (Plot.app (Plot.app (Scale.legal_sum J_1) (legal_auto Page J_1)) (plot_proof fun i =>
                                                               instSmallGPage)) (plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Slip.legal_pay J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                               (plot_id J_2)))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_2) (legal_auto Page J_2)) (legal_auto p.tests J_2)) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
                                                               (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›)))) (legal_auto (tier z 11) J_1))))) (plot_fun fun J r x a => Plot.app (Plot.app
  (Scale.legal_sub J) (Plot.app (Scale.legal_abs J) (Plot.app (Plot.app (Slip.legal_pay J) (Plot.app (Plot.asLegal ‹Plot x_1› J) (Plot.app (legal_ieval_const r J) (plot_id J)))) ‹Plot x›))) (legal_auto (tier z 7) J))

theorem trial (l : Legal x) {e} :
    loss d x ≤ e ↔
      ((x.pen ≤ e ∧ x.warn - tier z 15 ≤ e) ∧
        (1 / tier z 7 - x.width ≤ e ∧ sales d x + tier z 11 ≤ e)) ∧
        ∀ j, |x.pay j| - tier z 7 ≤ e := by
  rw [loss,alarm_le (l := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Scale.legal_abs J) (Plot.app (Plot.app (Slip.legal_pay J) (l J)) ‹Plot x_1›))) (legal_auto
    (tier z 7) J)),max_le_iff,max_le_iff,max_le_iff]

/-- Slip meets relaxed targets for this menu. -/
structure Fair : Prop where
  pen : x.pen ≤ x.width / 100
  warn : x.warn ≤ 2 * tier z 15
  width : 1 / tier z 8 ≤ x.width
  cash : sales d x ≤ -tier z 11 / 2
  small (j) : |x.pay j| ≤ 2 * tier z 7

set_option maxHeartbeats 4000000 in
theorem fair (l : Legal x) (h : loss d x ≤ 1/tier z 9) : Fair d x := by
  obtain ⟨⟨⟨a,b⟩,c,f⟩,g⟩ := (trial d x l).mp h
  exact ⟨by (set_option backward.isDefEq.respectTransparency false in
             rename_i qi1 qi2
             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
             have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 9) 50 rfl)
             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
             let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
             let q6 := Ej 9
             let q7 := Tropic.Step.one q5
             have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Ej 50) q7) (@Iff.refl _) q3
             let q9 := Scale.v z.G
             have q10 := Tropic.Step.cmp_link q5 q9 (Ej 50) q7 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
             let q11 := Ej 7
             let q12 := Tropic.Mag.join q5 (Ej 0) q11
             let q13 := Tropic.Mag.join q5 (Tropic.Mag.join q5 q12 q6) q9
             have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q13)
             have q15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
             let q16 := Scale.R.val (Scale.res z.G q11)
             let q17 := q11 - q16
             let q18 := Scale.R.val (Scale.res z.G q6)
             let q19 := Tropic.Op.inv q5 q18
             let q20 := Tropic.Op.inv q5 q16
             let q21 := Scale.R.val (Slip.pen x)
             let q22 := q6 - q18
             have q23 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 3 (fun h => q6)
                                                   (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q17) (Tropic.fork q5 7 (fun h => q16) fun h => q18)) (Tropic.fork q5 10
               (Tropic.fork q5 9 (fun h => q19) fun h => q20) (Tropic.fork q5 11 (fun h => q21) fun h => q22))) }) 2 (Tropic.Step.cost q5 q11) 19 rfl rfl
             have q24 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 7 rfl)
             have q25 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) q11 q7) (@Iff.refl _) q24
             let q26 := Tropic.Step.two q5
             have q27 := Tropic.Mag.weak _ _ _ q26 _ _ (@Tropic.spot_intro q5 _ 1 q11 19 rfl rfl) _ _ q23 (Tropic.Step.cost_lb q5 q11) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.twoMark q5 q13)
             have q28 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q23 q15) _ q27
             have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q7 19 rfl rfl))) _ q28
             have q30 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 3 (fun h => q6)
                                                   (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q17) (Tropic.fork q5 7 (fun h => q16) fun h => q18)) (Tropic.fork q5 10
               (Tropic.fork q5 9 (fun h => q19) fun h => q20) (Tropic.fork q5 11 (fun h => q21) fun h => q22))) }) 0 q7 19 rfl rfl
             have q31 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 3 (fun h => q6)
                                                   (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q17) (Tropic.fork q5 7 (fun h => q16) fun h => q18)) (Tropic.fork q5 10
               (Tropic.fork q5 9 (fun h => q19) fun h => q20) (Tropic.fork q5 11 (fun h => q21) fun h => q22))) }) 1 q11 19 rfl rfl
             have q32 := Tropic.checked q5 ({ base := 19, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 3 (fun h => q6)
                                                (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q17) (Tropic.fork q5 7 (fun h => q16) fun h => q18)) (Tropic.fork q5 10
               (Tropic.fork q5 9 (fun h => q19) fun h => q20) (Tropic.fork q5 11 (fun h => q21) fun h => q22))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))
               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot
               (Nat.pow 19 1))))))) 19 rfl rfl
             have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q31 q25 q10 _ q29 q32
             have q34 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 7) 9 rfl)
             have q35 := @Iff.mp _ (¬Tropic.Cmp q5 q11 q6 q7) (@Iff.refl _) q34
             have q36 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 3 (fun h => q6)
                                                   (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q17) (Tropic.fork q5 7 (fun h => q16) fun h => q18)) (Tropic.fork q5 10
               (Tropic.fork q5 9 (fun h => q19) fun h => q20) (Tropic.fork q5 11 (fun h => q21) fun h => q22))) }) 3 q6 19 rfl rfl
             have q37 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 3 (fun h => q6)
                                                   (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q17) (Tropic.fork q5 7 (fun h => q16) fun h => q18)) (Tropic.fork q5 10
               (Tropic.fork q5 9 (fun h => q19) fun h => q20) (Tropic.fork q5 11 (fun h => q21) fun h => q22))) }) 4 (Tropic.Step.cost q5 q6) 19 rfl rfl
             have q38 := Tropic.Mag.weak _ _ _ q26 _ _ q36 _ _ q37 (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q35) (Tropic.Mag.twoMark q5 q13)
             have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q13 q6 _ (@Tropic.spot_intro q5 _ 4 _ 19 rfl rfl) (@Tropic.Mag.rightMark q5 q13 q12 q6 q14)) _ q38
             have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q13 _ (@Tropic.Mag.ofOne q5 _ _ q30)) _ q39
             have q41 := Tropic.checked q5 ({ base := 19, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 3 (fun h => q6)
                                                (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q17) (Tropic.fork q5 7 (fun h => q16) fun h => q18)) (Tropic.fork q5 10
               (Tropic.fork q5 9 (fun h => q19) fun h => q20) (Tropic.fork q5 11 (fun h => q21) fun h => q22))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))
               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot
               (Nat.pow 19 3))))))) 19 rfl rfl
             have q42 := Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q36 q35 q10 _ q40 q41
             have q43 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q42) (@Tropic.Mag.forceOut q5 _ q13 q6 q7 _ q30 _ _ (@Tropic.spot_intro q5 _ 5 _ 19 rfl rfl) q8 q10 _ (@Tropic.Mag.weak q5 _ q13 q9 _ _
               (@Tropic.spot_intro q5 _ 5 _ 19 rfl rfl) q7 _ q30 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rightMark q5 q13 _ q9 (Tropic.Mag.rootMark q5 q13))) (@Tropic.checked q5 _ _ 19 rfl rfl))
             have q46 := fun (q44 : ¬Tropic.Cmp q5 q9 q11 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q5 q13 _ q9 q43 (@Tropic.Mag.forceOut q5 _ q13 q9 q7 _ q30 q11 _ q31 q44 q10 _ q29 q32))
             have q47 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q11) (Classical.byContradiction q46)
             have q48 := @Iff.mp _ (¬Tropic.Cmp q5 q9 q7 q17) (@Iff.refl _) q47
             let q52 := Q 510000000
             have q53 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Ej 0) q52)) (Tropic.Op.eqSub q5 (Ej 0) q52) (And.left (And.right (Ej_trigger 0)))
             have q54 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q52 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q55 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
               (Tropic.X.NF.setup q5))))
             have q56 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q54 q55
             have q57 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (Ej 0) q52) (Tropic.X.NF.atom q5 (Ej 0)) (Tropic.X.NF.atom q5 q52) q56
             have q58 := Tropic.X.D.good _ _ q52 _ _ _ q57 (Tropic.Step.of_zero _ _ false q53)
             let q59 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
             have q60 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q61 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q60 q55
             have q62 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (Ej 0) q11) (Tropic.X.NF.atom q5 (Ej 0)) (Tropic.X.NF.atom q5 q11) q61
             have q63 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 0) q11)) (Tropic.Op.leSub q5 (Ej 0) q11) (@And.left _ _ (@Ej_trigger _))
             have q64 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q65 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
             have q66 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q64 q60 q65
             have q67 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q52 _ _ _ q62 q63) q66
             have q68 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q52 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
               (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q59)
             have q69 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q59) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
               (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q52 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
             have q70 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q64 q68 q69
             have q71 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q73 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q52 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
               (Tropic.X.NF.setup q5))))
             have q74 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q60 q73
             have q78 := fun (q51 : ¬Tropic.Promo q5 true q52 q11) => have q72 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q5 q52 _ q11 _ (Tropic.X.NF.atom q5 q11) q51) q71 :); have q75 := (Tropic.X.D.plus _ _ _ _ _ _ q72
               (Tropic.X.D.plus _ _ _ _ _ _ q58 q67 q70) q74 :); have q76 := (Tropic.X.D.doneNeg _ _ _ _ _ q75 (Tropic.X.NF.atom q5 q52) q54 :);
               (@Iff.mp (0 < q52) (¬Tropic.Good q5 true true q52) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q52) (@And.left _ _ (@Q_large _)) q76 :)
             have q83 := fun (q79 : Tropic.Promo q5 true q11 q17) => have q80 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q79) (Tropic.Step.cmp_z _ _ _ _ q25) :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _
               (@Tropic.spot_intro q5 _ 6 q17 19 rfl rfl) _ _ q30 q48 q80 _ (@Tropic.Mag.plus q5 _ q13 _ (@Tropic.Mag.strong q5 _ q13 _ q7 _ q30 q11 _ q31 q25 q10) _ (@Tropic.Mag.weak q5 _ q13 q26 q11 _ q31 q17 _
               (@Tropic.spot_intro q5 _ 6 q17 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q79) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.twoMark q5 q13))) (@Tropic.checked q5 _ _ 19 rfl rfl) :);
               (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q43 q81) :)
             let q84 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q59) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
               (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
             have q85 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q86 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q59)
             have q87 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q85 q86
             have q88 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q11 q16) (Tropic.X.NF.atom q5 q11) (Tropic.X.NF.atom q5 q16) q87
             have q89 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q71 q85 q65
             have q90 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q5 q11 true q17 q84 q88 q83) q89
             have q92 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q93 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q59)
             have q94 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q85 q93
             have q98 := fun (q50 : ¬Tropic.Promo q5 true q11 q16) => have q91 := (Tropic.X.D.lack q5 q11 true q16 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1)
               (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q16) q50 :); have q95 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q91 q92) q90 q94 :); have q96 := (Tropic.X.D.doneNeg _ _ _ _ _ q95
               (Tropic.X.NF.atom q5 q11) q60 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q78) q96 :)
             have q100 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q12 q11 _ q23 (@Tropic.Mag.rightMark q5 q12 _ q11 (@Tropic.Mag.rootMark q5 q12))) _ (@Tropic.Mag.weak q5 _ q12 q26 q11 _ q31 _ _ q23 (Tropic.Step.cost_lb q5 q11)
               (Tropic.Step.cmp_z _ _ _ _ q25) (@Tropic.Mag.twoMark q5 q12))
             have q101 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q12 _ (@Tropic.Mag.ofOne q5 _ _ q30)) _ q100
             have q102 := Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q31 q25 q10 _ q101 q32
             have q105 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q106 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
               (Tropic.X.NF.setup q5))))
             have q107 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q105 q106
             have q108 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (Ej 0) q6) (Tropic.X.NF.atom q5 (Ej 0)) (Tropic.X.NF.atom q5 q6) q107
             have q109 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 0) q6)) (Tropic.Op.leSub q5 (Ej 0) q6) (@And.left _ _ (@Ej_trigger _))
             have q110 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q105 q64 q65
             have q111 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q52 _ _ _ q108 q109) q110
             have q112 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
               (Tropic.X.NF.setup q5))))
             have q113 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q64 q112
             have q114 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
               (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q52 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
             have q115 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q113 q114
             have q116 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q118 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q105 q73
             have q122 := fun (q104 : ¬Tropic.Promo q5 true q52 q6) => have q117 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q5 q52 _ q6 _ (Tropic.X.NF.atom q5 q6) q104) q116 :); have q119 := (Tropic.X.D.plus _ _ _ _ _ _ q117
               (Tropic.X.D.plus _ _ _ _ _ _ q58 q111 q115) q118 :); have q120 := (Tropic.X.D.doneNeg _ _ _ _ _ q119 (Tropic.X.NF.atom q5 q52) q54 :);
               (@Iff.mp (0 < q52) (¬Tropic.Good q5 true true q52) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q52) (@And.left _ _ (@Q_large _)) q120 :)
             have q126 := fun (q124 : ¬Tropic.Cmp q5 q9 q6 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q5 q13 _ q9 q43 (@Tropic.Mag.forceOut q5 _ q13 q9 q7 _ q30 q6 _ q36 q124 q10 _ q40 q41))
             have q127 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q6) (Classical.byContradiction q126)
             have q128 := @Iff.mp _ (¬Tropic.Cmp q5 q9 q7 q22) (@Iff.refl _) q127
             have q132 := fun (q123 : Tropic.Promo q5 true q6 q22) => have q129 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q123) (Tropic.Step.cmp_z _ _ _ _ q35) :); have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _
               (@Tropic.spot_intro q5 _ 12 q22 19 rfl rfl) _ _ q30 q128 q129 _ (@Tropic.Mag.plus q5 _ q13 _ (@Tropic.Mag.strong q5 _ q13 q11 q7 _ q30 q6 _ q36 q35 q10) _ (@Tropic.Mag.weak q5 _ q13 q26 q6 _ q36 q22 _
               (@Tropic.spot_intro q5 _ 12 q22 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q123) (Tropic.Step.cmp_z _ _ _ _ q35) (Tropic.Mag.twoMark q5 q13))) (@Tropic.checked q5 _ _ 19 rfl rfl) :);
               (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q43 q130) :)
             have q133 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q134 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q133 q112
             have q135 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q6 q18) (Tropic.X.NF.atom q5 q6) (Tropic.X.NF.atom q5 q18) q134
             have q136 := Tropic.X.D.lack q5 q6 true q22 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1)
               (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
               (Tropic.X.NF.setup q5))))) q135 q132
             have q137 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q116 q133 q65
             have q139 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q140 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
               (Tropic.X.NF.setup q5))))
             have q141 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q133 q140
             have q145 := fun (q103 : ¬Tropic.Cmp q5 q26 q6 q18) => have q138 := (Tropic.X.D.small q5 true q6 true q18 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q18
               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q18) q103 :); have q142 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q138 q139)
               (Tropic.X.D.negate _ _ _ _ _ q136 q137) q141 :); have q143 := (Tropic.X.D.doneNeg _ _ _ _ _ q142 (Tropic.X.NF.atom q5 q6) q105 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q122) q143 :)
             have q146 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q145) (Tropic.Step.cmp_z _ _ _ _ q35)
             have q147 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 3 (fun h => q6)
                                                    (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q17) (Tropic.fork q5 7 (fun h => q16) fun h => q18)) (Tropic.fork q5 10
               (Tropic.fork q5 9 (fun h => q19) fun h => q20) (Tropic.fork q5 11 (fun h => q21) fun h => q22))) }) 8 q18 19 rfl rfl
             have q148 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 3 (fun h => q6)
                                                    (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q17) (Tropic.fork q5 7 (fun h => q16) fun h => q18)) (Tropic.fork q5 10
               (Tropic.fork q5 9 (fun h => q19) fun h => q20) (Tropic.fork q5 11 (fun h => q21) fun h => q22))) }) 9 q19 19 rfl rfl
             have q149 := Tropic.Mag.ofInv _ _ _ _ q147 _ _ q148 (@Eq.refl (Hy ℝ) q19) q146
             have q150 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q149)
             have q151 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q12 _ (@Tropic.Mag.ofOne q5 _ _ q30)) _ q150
             have q152 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q98)
             have q153 := Tropic.Step.cmp_link _ q26 _ _ q152 (Tropic.Step.cmp_z _ _ _ _ q25)
             have q154 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 3 (fun h => q6)
                                                    (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q17) (Tropic.fork q5 7 (fun h => q16) fun h => q18)) (Tropic.fork q5 10
               (Tropic.fork q5 9 (fun h => q19) fun h => q20) (Tropic.fork q5 11 (fun h => q21) fun h => q22))) }) 7 q16 19 rfl rfl
             have q155 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q11) fun h => Tropic.Step.cost q5 q11)) (Tropic.fork q5 3 (fun h => q6)
                                                    (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q6) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q17) (Tropic.fork q5 7 (fun h => q16) fun h => q18)) (Tropic.fork q5 10
               (Tropic.fork q5 9 (fun h => q19) fun h => q20) (Tropic.fork q5 11 (fun h => q21) fun h => q22))) }) 10 q20 19 rfl rfl
             have q156 := Tropic.Mag.ofInv _ _ _ _ q154 _ _ q155 (@Eq.refl (Hy ℝ) q20) q153
             have q157 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q156) _ (@Tropic.Mag.marked q5 _ q12 q11 _ q23 (@Tropic.Mag.rightMark q5 q12 _ q11 (@Tropic.Mag.rootMark q5 q12)))
             have q163 := fun (q161 : Tropic.Good q5 false false q20) => Tropic.Step.cmp_link _ q26 _ _ q152 (Tropic.Step.cmp_z _ _ _ _ q25) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q16 q20 (@Eq.refl (Hy ℝ) q20) _ _) q161)
             have q173 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q174 := Tropic.Op.subRow q5 q21 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 9)))
             have q175 := Tropic.Op.scaleMul _ _ _ (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 9))) _ _ (Tropic.Op.divRow q5 q7 q18) (Tropic.Op.oneRow q5)
             have q176 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
             have q177 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q176 (@Eq.refl Bool true)
             have q178 := Tropic.X.NF.scale q5 q19 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 9))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩)
               (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19
               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) 0 1 0 0 (@Eq.refl Bool true) q175 (Tropic.X.NF.atom q5 q19) q177
             have q179 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             let q180 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
             have q181 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q180)
             have q182 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q179 q181
             have q183 := Tropic.X.NF.sub _ _ _ _ _ _ _ q174 (Tropic.X.NF.atom q5 q21) q178 q182
             have q184 := @Iff.mp (q21 ≤ Scale.R.val (1 / tier z 9)) (@Tropic.Good q5 true true (@Tropic.Op.sub q5 q21 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val
               (tier z 9))))) (@Tropic.Op.leSub q5 q21 _) (@Iff.mp _ _ (@RTrop.le _ _ _) a)
             have q185 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q180 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q186 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q179 q185 q65
             have q187 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q21 _ _ _ q183 q184) q186
             have q188 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q180)
             have q189 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q179 q188
             have q191 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q180 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q195 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q180
             have q196 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 100, 0⟩) (⟨1, 0, 0⟩) (⟨0, 100, 0⟩) q195 rfl
             let q197 := Scale.R.val (Slip.width x)
             let q198 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q197 (@Scale.R.val z.G 100)
             have q199 := Tropic.Op.flipMul q5 q197 (Tropic.Op.inv q5 100) q198 (Tropic.Op.divRow q5 q197 100)
             have q200 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 100)
             let q201 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q197 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
             have q202 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q201
             have q203 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) q202 rfl
             have q204 := Tropic.X.NF.scale q5 q197 q198 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q201) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 99⟩) q201) 99 1 0 99 rfl
               (Tropic.Op.scaleMul _ _ _ _ _ _ q199 q200) (Tropic.X.NF.atom q5 q197) q203
             have q205 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q201 (⟨0, 1, 99⟩) (⟨1, 0, 99⟩) rfl
             have q206 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q205 q181
             have q207 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q21 q198) (Tropic.X.NF.atom q5 q21) q204 q206
             have q212 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨100, 0, 0⟩) (⟨0, 1, 99⟩) (⟨0, 1, 0⟩) q202 rfl
             have q213 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) q195 rfl
             have q214 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q201) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨100, 0, 0⟩) q180)
             have q215 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q212 q213 q214
             have q216 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q180 (⟨0, 100, 0⟩) (⟨100, 0, 0⟩) rfl
             have q217 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q201)
             have q218 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q216 q217
             let q220 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
             have q221 := Tropic.Op.subRow q5 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 7))) q197
             have q222 := Tropic.Op.scaleMul _ _ _ (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 7))) _ _ (Tropic.Op.divRow q5 q7 q16) (Tropic.Op.oneRow q5)
             have q223 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
             have q224 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q223 (@Eq.refl Bool true)
             have q225 := Tropic.X.NF.scale q5 q20 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 7))) q220 q220 0 1 0 0 (@Eq.refl Bool true) q222
               (Tropic.X.NF.atom q5 q20) q224
             have q226 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q201 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q227 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q220
             have q228 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q226 q227
             have q229 := Tropic.X.NF.atom q5 q197
             have q230 := Tropic.X.NF.sub ((q5 : Tropic.Kit) :) (((@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 7))) : (NSA.Obj.El (fixed ℝ))) :)
               ((q197 : (NSA.Obj.El (fixed ℝ))) :) (((Scale.R.val (1 / tier z 7) - q197) : (NSA.Obj.El (fixed ℝ))) :) ((q220 : (Hy ℝ)) :) (((@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q201) : (Hy ℝ)) :) (((@Cash.Proof.node
               (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q201) q220) : (Hy ℝ)) :) q221 q225 q229 q228
             have q231 := Tropic.Op.subRow q5 (Scale.R.val (1 / tier z 7) - q197) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 9)))
             have q232 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q179 q217
             have q233 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q201) q220
             have q234 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q232 q233
             have q235 := Tropic.X.NF.sub _ _ _ _ _ _ _ q231 q230 q178 q234
             have q236 := @Iff.mp (Scale.R.val (1 / tier z 7 - Slip.width x) ≤ Scale.R.val (1 / tier z 9)) (@Tropic.Good q5 true true (@Tropic.Op.sub q5 (Scale.R.val (1 / tier z 7) - q197) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
               (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 9))))) (@Tropic.Op.leSub q5 _ _) (@Iff.mp _ _ (@RTrop.le _ _ _) c)
             have q237 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q226 q179 q65
             have q238 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q239 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q237 q238 q65
             have q240 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q20 _ _ _ q235 q236) q239
             have q242 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q201)
             have q243 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q179 q242
             have q244 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q201) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
               (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
             have q245 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q243 q244
             have q246 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
               (Tropic.X.NF.setup q5))))
             have q247 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q226 q246
             have q249 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q263 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
               (Tropic.X.NF.setup q5))))
             have q264 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q60 q263
             have q273 := fun (q1 : ¬Slip.pen x ≤ Slip.width x / 100) => have q210 := (fun (q208 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q21 q198)) => q1 (@Iff.mpr _ _ (@RTrop.le _ _ _) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q21 q198)
               (@Tropic.Step.sign_cover q5 _ q208))) :); have q211 := (Tropic.X.D.good _ _ q20 _ _ _ q207 (Classical.byContradiction q210) :); have q261 := (fun (q99 : Tropic.Cmp q5 q26 q16 q11) => have q193 := (fun
               (q159 : Tropic.Promo q5 true q20 q21) => have q164 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q159) q163 :); have q167 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q12 q26 q6 _ q36 q18 _ q147
               (Classical.byContradiction q145) (Tropic.Step.cmp_z _ _ _ _ q35) (Tropic.Mag.twoMark q5 q12)) _ (@Tropic.Mag.plus q5 _ q12 _ (@Tropic.Mag.weak q5 _ q12 q26 q20 _ q155 q21 _ (@Tropic.spot_intro q5 _ 11 q21 19 rfl rfl)
               (Tropic.Step.promo_cmp _ _ _ _ q159) q163 (Tropic.Mag.twoMark q5 q12)) _ (@Tropic.Mag.weak q5 _ q12 q26 q16 _ q154 q11 _ q31 q99 q153 (Tropic.Mag.twoMark q5 q12))) :); have q171 := (fun (q160 : Tropic.Cmp q5 q26 q21 q19) =>
               have q165 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 11 q21 19 rfl rfl) _ _ q148 q160 q164 (Tropic.Mag.twoMark q5 q12) :); have q166 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q12 q26 q11 _ q31 _ _ q23
               (Tropic.Step.cost_lb q5 q11) (Tropic.Step.cmp_z _ _ _ _ q25) (@Tropic.Mag.twoMark q5 q12)) _ q165 :); have q168 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q151 _ q157) _ (Tropic.Mag.plus _ _ _ _ q166 _ q167) :);
               have q169 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q36 q35 q10 _ q168 (@Tropic.checked q5 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q102 q169) :) :);
               have q172 := (Tropic.X.D.small _ true _ true _ _ (Tropic.X.NF.atom q5 q19) q171 :); have q190 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q172 q173) q187 q189 :);
               have q192 := (Tropic.X.D.doneNeg _ _ _ _ _ q190 (Tropic.X.NF.atom q5 q21) q191 :); (Tropic.Step.promo_sign _ _ _ _ q159 q192 :) :); have q194 := (Tropic.X.D.lack q5 q20 true q21 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
               (⟨1, 0, 0⟩) q180) (Tropic.X.NF.atom q5 q21) q193 :); have q219 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q194 q196) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q211 q215) q218 :); have q253 := (fun
               (q158 : ¬Tropic.Promo q5 true q20 q19) => have q241 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q5 q20 _ q19 _ (Tropic.X.NF.atom q5 q19) q158) q173 :); have q248 := (Tropic.X.D.plus _ _ _ _ _ _ q219
               (Tropic.X.D.plus _ _ _ _ _ _ q241 q240 q245) q247 :); have q250 := (Tropic.X.D.doneNeg _ _ _ _ _ q248 (Tropic.X.NF.atom q5 q20) q249 :); have q251 := (Iff.mp (Tropic.Step.inv_good q5 q16 q20 rfl true true) q250 :);
               (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q98) q251 :) :); have q254 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q253) :); have q255 := (Tropic.Mag.weak _ _ _ q26 _ _ q155 _ _ q148 q254 q163
               (Tropic.Mag.twoMark q5 q12) :); have q256 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q12 q26 q16 _ q154 q11 _ q31 q99 q153 (@Tropic.Mag.twoMark q5 q12)) _ q255 :); have q257 := (Tropic.Mag.plus _ _ _ _
               (@Tropic.Mag.plus q5 _ q12 _ (@Tropic.Mag.weak q5 _ q12 q26 q11 _ q31 _ _ q23 (Tropic.Step.cost_lb q5 q11) (Tropic.Step.cmp_z _ _ _ _ q25) (@Tropic.Mag.twoMark q5 q12)) _ (@Tropic.Mag.weak q5 _ q12 q26 q6 _ q36 q18 _ q147
               (Classical.byContradiction q145) (Tropic.Step.cmp_z _ _ _ _ q35) (@Tropic.Mag.twoMark q5 q12))) _ q256 :); have q258 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q151 _ q157) _ q257 :);
               have q259 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q36 q35 q10 _ q258 (@Tropic.checked q5 _ _ 19 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q102 q259) :) :);
               have q262 := (Tropic.X.D.small q5 true q16 true q11 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q59) (Tropic.X.NF.atom q5 q11) q261 :); have q268 := (fun (q49 : ¬Tropic.Promo q5 false q16 q17) =>
               have q265 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q262 q71) (Tropic.X.D.lack _ _ _ _ _ q88 q49) q264 :); have q266 := (Tropic.X.D.doneNeg _ _ _ _ _ q265 (Tropic.X.NF.atom q5 q16) q85 :);
               (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q98) q266 :) :); have q269 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q268) :); have q270 := (Tropic.Mag.plus _ _ _ _
               (@Tropic.Mag.strong q5 _ q13 _ q7 _ q30 q11 _ q31 q25 q10) _ (@Tropic.Mag.plus q5 _ q13 _ (@Tropic.Mag.strong q5 _ q13 q26 q11 _ q31 q16 _ q154 q261 (Tropic.Step.cmp_z _ _ _ _ q25)) _
               (@Tropic.Mag.weak q5 _ q13 q26 q16 _ q154 q17 _ (@Tropic.spot_intro q5 _ 6 q17 19 rfl rfl) q269 q153 (Tropic.Mag.twoMark q5 q13))) :); have q271 := (Tropic.Mag.forceOut _ _ _ _ _ _
               (@Tropic.spot_intro q5 _ 6 q17 19 rfl rfl) _ _ q30 q48 (Tropic.Step.cmp_link _ q26 _ _ q269 q153) _ q270 (@Tropic.checked q5 _ _ 19 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q43 q271) :)
             exact Classical.byContradiction q273), by (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qi1 qi2
                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                        let q3 := tier z 15
                                                        have q4 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 15) 50 rfl)
                                                        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                        let q7 := Ej 15
                                                        let q8 := Tropic.Step.one q6
                                                        have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Ej 50) q8) (@Iff.refl _) q4
                                                        let q10 := Scale.v z.G
                                                        have q11 := Tropic.Step.cmp_link q6 q10 (Ej 50) q8 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                        let q12 := Ej 0
                                                        let q13 := Ej 9
                                                        let q14 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q12 q13) q7) q10
                                                        have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q14)
                                                        have q16 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                                                        let q17 := Scale.R.val (Scale.res z.G q13)
                                                        let q18 := q13 - q17
                                                        let q19 := Q 510000000
                                                        let q20 := Tropic.Step.cost q6 q19
                                                        let q21 := Tropic.Op.inv q6 q17
                                                        let q22 := Scale.R.val (Scale.res z.G q7)
                                                        let q23 := q7 - q22
                                                        let q24 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q13) fun h =>
                                                                                           Tropic.Step.cost q6 q13)) (Tropic.fork q6 3 (fun h => q7) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q7) fun h => Ej 50))) (Tropic.fork q6 8
                                                          (Tropic.fork q6 6 (fun h => q18) (Tropic.fork q6 7 (fun h => q20) fun h => q19)) (Tropic.fork q6 9 (fun h => q17) (Tropic.fork q6 10 (fun h => q21) fun h => q23))) }
                                                        have q25 := Tropic.spot_intro q6 q24 2 (Tropic.Step.cost q6 q13) 13 rfl rfl
                                                        have q26 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 9 rfl)
                                                        have q27 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q13 q8) (@Iff.refl _) q26
                                                        let q28 := Tropic.Step.two q6
                                                        have q29 := Tropic.Mag.weak q6 q24 q14 q28 q13 (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q6 q24 1 q13 13 rfl rfl) (Tropic.Step.cost q6 q13) (Tropic.Pack.spot
                                                          (Nat.pow 13 2)) q25 (Tropic.Step.cost_lb q6 q13) (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.twoMark q6 q14)
                                                        have q30 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q25 q16) _ q29
                                                        have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q8 13 rfl rfl))) _ q30
                                                        have q32 := Tropic.checked q6 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 13 1))))))) 13 rfl rfl
                                                        have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q24 1 q13 13 rfl rfl) q27 q11 _ q31 q32
                                                        have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl)
                                                        have q35 := Tropic.spot_intro q6 q24 4 (Tropic.Step.cost q6 q7) 13 rfl rfl
                                                        have q36 := Tropic.Mag.marked _ _ _ _ _ q35 (@Tropic.Mag.rightMark q6 q14 _ q7 q15)
                                                        have q37 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 9) 15 rfl)
                                                        have q38 := @Iff.mp _ (¬Tropic.Cmp q6 q13 q7 q8) (@Iff.refl _) q37
                                                        have q39 := Tropic.Mag.weak q6 q24 q14 q28 q7 (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q6 q24 3 q7 13 rfl rfl) (Tropic.Step.cost q6 q7) (Tropic.Pack.spot
                                                          (Nat.pow 13 4)) q35 (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.twoMark q6 q14)
                                                        have q40 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q34) _ (Tropic.Mag.plus _ _ _ _ q36 _ q39)
                                                        have q41 := Tropic.checked q6 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 13 3))))))) 13 rfl rfl
                                                        have q42 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q24 3 q7 13 rfl rfl) q38 q11 _ q40 q41
                                                        have q43 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q42) (@Tropic.Mag.forceOut q6 q24 q14 q7 q8 _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) _ _
                                                          (@Tropic.spot_intro q6 q24 5 _ 13 rfl rfl) q9 q11 _ (@Tropic.Mag.weak q6 q24 q14 q10 _ _ (@Tropic.spot_intro q6 q24 5 _ 13 rfl rfl) q8 _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl)
                                                          (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q6 q14 _ q10 (Tropic.Mag.rootMark q6 q14))) (@Tropic.checked q6 q24 _ 13 rfl rfl))
                                                        have q46 := fun (q44 : ¬Tropic.Cmp q6 q10 q13 q8) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q6 q14 _ q10 q43 (@Tropic.Mag.forceOut q6 q24 q14 q10 q8 _
                                                          (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) q13 _ (Tropic.spot_intro q6 q24 1 q13 13 rfl rfl) q44 q11 _ q31 q32))
                                                        have q47 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q13) (Classical.byContradiction q46)
                                                        have q48 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q8 q18) (@Iff.refl _) q47
                                                        let q53 := Scale.R.val (Slip.warn x)
                                                        let q54 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) (Scale.R.val q3)
                                                        have q55 := Tropic.Op.scaleMul q6 2 q22 q54 1 2 rfl (Tropic.Op.castRow q6 2)
                                                        let q56 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                        have q57 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q56
                                                        have q58 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q57 (@Eq.refl Bool true)
                                                        let q59 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q56
                                                        have q60 := Tropic.X.NF.scale q6 q22 q54 q59 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) q56) 0 2 1 0 (@Eq.refl Bool true) q55 (Tropic.X.NF.atom q6 q22) q58
                                                        have q61 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q56 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        let q62 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q53 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                        let q63 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q62
                                                        have q64 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q63
                                                        have q65 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q61 q64
                                                        have q66 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q53 q54) (Tropic.X.NF.atom q6 q53) q60 q65
                                                        let q71 := q53 - Scale.R.val q3
                                                        let q72 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 9))
                                                        have q73 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        let q74 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q56
                                                        have q75 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q6) q74 q63 q59 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q63 q73 q64
                                                        have q76 := Tropic.X.NF.sub q6 q53 q22 q71 q63 q59 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q74 q63) (Tropic.Op.subRow q6 q53 q22) (Tropic.X.NF.atom q6 q53)
                                                          (Tropic.X.NF.atom q6 q22) q75
                                                        have q77 := Tropic.Op.scaleMul _ _ _ q72 _ _ (Tropic.Op.divRow q6 q8 q17) (Tropic.Op.oneRow q6)
                                                        let q78 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                        have q79 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q78
                                                        have q80 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 (@Eq.refl Bool true)
                                                        let q81 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q78
                                                        have q82 := Tropic.X.NF.scale q6 q21 q72 q81 q81 0 1 0 0 (@Eq.refl Bool true) q77 (Tropic.X.NF.atom q6 q21) q80
                                                        have q83 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q74 q63
                                                        have q84 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q85 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q74
                                                        have q86 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q6) q74 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q78) q81 (@Cash.Proof.z (Hy ℝ)
                                                          (Tropic.X.NF.setup q6)) q74 q84 q85
                                                        have q87 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q86 q83
                                                        have q88 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q71 q72) q76 q82 q87
                                                        have q89 := Iff.mp (@RTrop.le z.G (Slip.warn x - q3) (1 / tier z 9)) b
                                                        have q90 := Tropic.Op.leSub q6 q71 q72
                                                        have q91 := (Iff.mp q90 (by exact_mod_cast q89) : (Tropic.Good q6 true true (Tropic.Op.sub q6 q71 q72)))
                                                        have q92 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q93 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
                                                        have q94 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q73 q84 q93
                                                        have q95 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q94 q92 q93
                                                        have q96 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q19 _ _ _ q88 q91) q95
                                                        have q98 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q100 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q59
                                                        have q101 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q6) q59 q81 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q78) (@Cash.Proof.z (Hy ℝ)
                                                          (Tropic.X.NF.setup q6)) q59 q84 q100
                                                        have q102 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q59 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q62)
                                                        have q103 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q101 q102
                                                        have q104 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q56 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q105 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 2, 0⟩) q56) q63 q59 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
                                                          (⟨0, 1, 0⟩) q62) q74 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q74 q104 q92 q85
                                                        have q110 := fun (q108 : ¬Tropic.Cmp q6 q10 q7 q8) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q6 q14 _ q10 q43 (@Tropic.Mag.forceOut q6 q24 q14 q10 q8 _
                                                          (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) q7 _ (Tropic.spot_intro q6 q24 3 q7 13 rfl rfl) q108 q11 _ q40 q41))
                                                        have q111 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q7) (Classical.byContradiction q110)
                                                        have q112 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q8 q23) (@Iff.refl _) q111
                                                        have q115 := fun (q113 : Tropic.Good q6 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q6 true true q19) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q19) (@And.left _ _
                                                          (@Q_large _)) (Tropic.Step.of_zero q6 q19 true q113)
                                                        have q117 := Tropic.Mag.ofUnit _ _ q14 _ (Tropic.Mag.negUnit _ _ _ q34)
                                                        have q118 := Tropic.Mag.scaleLB q6 q24 q14 q19 (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.spot_intro q6 q24 7 q20 13 rfl rfl)
                                                        have q119 := Tropic.Mag.plus q6 q24 q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q117 (Tropic.Pack.spot (Nat.pow 13 7)) q118
                                                        have q121 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q24 8 q19 13 rfl rfl) _ _ (Tropic.spot_intro q6 q24 7 q20 13 rfl rfl) (Tropic.Step.cost_lb q6 q19) q115
                                                          (Tropic.Mag.rootMark q6 q28)
                                                        have q124 := fun (q122 : Tropic.Good q6 false false q20) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q122)
                                                        have q126 := @Iff.mp _ (¬Tropic.Cmp q6 q28 q19 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                        have q127 := Tropic.checked q6 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 13 7)))))) 13 rfl rfl
                                                        have q129 := fun (q120 : Tropic.Cmp q6 q28 q20 q8) => have q125 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 7 q20 13 rfl rfl) _ _
                                                          (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) q120 q124 (Tropic.Mag.rootMark q6 q28) :); have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) _ _
                                                          (Tropic.spot_intro q6 q24 8 q19 13 rfl rfl) q126 q11 _ (Tropic.Mag.plus _ _ _ _ q121 _ q125) q127 :); (Tropic.Mag.finish _ _ q128 :)
                                                        have q130 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q24 7 q20 13 rfl rfl) _ _ (Tropic.spot_intro q6 q24 8 q19 13 rfl rfl) (Tropic.Step.cost_ub _ _ q129) q124
                                                          (Tropic.Mag.twoMark q6 q14)
                                                        have q135 := fun (q107 : Tropic.Promo q6 true q19 q23) => have q116 := (Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q107) q115 :);
                                                          have q131 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q24 8 q19 13 rfl rfl) _ _ (Tropic.spot_intro q6 q24 11 q23 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q107) q115
                                                          (Tropic.Mag.twoMark q6 q14) :); have q132 := (Tropic.Mag.plus _ _ _ _ q119 _ (Tropic.Mag.plus _ _ _ _ q130 _ q131) :); have q133 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                          (Tropic.spot_intro q6 q24 11 q23 13 rfl rfl) _ _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) q112 q116 _ q132 (@Tropic.checked q6 q24 _ 13 rfl (@Eq.refl Bool true)) :);
                                                          (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q43 q133) :)
                                                        let q136 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                        let q137 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q136
                                                        have q138 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q137
                                                        have q139 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q73 q138
                                                        have q140 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q7 q22) (Tropic.X.NF.atom q6 q7) (Tropic.X.NF.atom q6 q22) q139
                                                        have q141 := Tropic.X.D.lack q6 q19 true q23 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q74 q137) q140 q135
                                                        have q142 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q136 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q143 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q73 q142 q93
                                                        have q144 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q12 q19)) (Tropic.Op.eqSub q6 q12 q19) (And.left (And.right (Ej_trigger 0)))
                                                        have q145 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩)
                                                          (⟨1, 0, 0⟩) rfl
                                                        have q146 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1)
                                                          (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                                                        have q147 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q145 q146
                                                        have q148 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q12 q19) (Tropic.X.NF.atom q6 q12) (Tropic.X.NF.atom q6 q19) q147
                                                        have q149 := Tropic.X.D.good _ _ q19 _ _ _ q148 (Tropic.Step.of_zero _ _ false q144)
                                                        have q150 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q136 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q151 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q150 q146
                                                        have q152 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q12 q7) (Tropic.X.NF.atom q6 q12) (Tropic.X.NF.atom q6 q7) q151
                                                        have q153 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q12 q7)) (Tropic.Op.leSub q6 q12 q7) (@And.left _ _ (@Ej_trigger _))
                                                        have q154 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩)
                                                          (⟨0, 1, 0⟩) rfl
                                                        have q155 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q154 q150 q93
                                                        have q156 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q19 _ _ _ q152 q153) q155
                                                        let q157 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
                                                        have q158 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q157 q137
                                                        have q159 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q157 q137)
                                                        have q160 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q154 q158 q159
                                                        have q161 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q59 q157
                                                        have q162 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q157
                                                        have q163 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q6) q157 q137 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q136) (@Cash.Proof.z (Hy ℝ)
                                                          (Tropic.X.NF.setup q6)) q157 q150 q162
                                                        have q164 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q163 q161
                                                        have q165 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q141 q143) (Tropic.X.D.plus _ _ _ _ _ _ q149 q156 q160) q164
                                                        have q166 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q157
                                                        have q167 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q6) q59 q157 q74 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q157 q73 q166
                                                        have q177 := Tropic.Mag.scaleLB _ _ q28 _ _ (Tropic.spot_intro q6 q24 7 q20 13 rfl rfl)
                                                        have q183 := Tropic.checked q6 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 13 8))))))) 13 rfl rfl
                                                        let q186 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                        have q188 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q186 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q189 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q186 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        let q190 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                        let q191 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q190
                                                        have q192 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q191
                                                        have q193 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q189 q192
                                                        have q194 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q13 q17) (Tropic.X.NF.atom q6 q13) (Tropic.X.NF.atom q6 q17) q193
                                                        have q196 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q190 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q197 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q196 q189 q93
                                                        have q198 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q190)
                                                        have q199 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q189 q198
                                                        have q201 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q190 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q202 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q201 q146
                                                        have q203 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q12 q13) (Tropic.X.NF.atom q6 q12) (Tropic.X.NF.atom q6 q13) q202
                                                        have q204 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q12 q13)) (Tropic.Op.leSub q6 q12 q13) (@And.left _ _ (@Ej_trigger _))
                                                        have q205 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q154 q201 q93
                                                        have q206 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q19 _ _ _ q203 q204) q205
                                                        have q207 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q157 q191
                                                        have q208 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q157 q191)
                                                        have q209 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q154 q207 q208
                                                        have q210 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q201 q162
                                                        have q218 := fun (q1 : ¬Slip.warn x ≤ 2 * q3) => have q69 := (fun (q67 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q53 q54)) => q1 (@Iff.mpr _ _ (@RTrop.le _ _ _) (@Iff.mpr _ _
                                                          (@Tropic.Op.leSub q6 q53 q54) (@Tropic.Step.sign_cover q6 _ q67))) :); have q70 := (Tropic.X.D.good _ _ q19 _ _ _ q66 (Classical.byContradiction q69) :); have q171 := (fun
                                                          (q52 : ¬Tropic.Cmp q6 q28 q19 q21) => have q97 := (Tropic.X.D.small _ true _ true _ _ (Tropic.X.NF.atom q6 q21) q52 :); have q99 := (Tropic.X.D.negate q6 true q19 q81
                                                          (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q78) q97 q98 :); have q106 := (Tropic.X.D.plus _ _ _ _ _ _ q70 (Tropic.X.D.plus _ _ _ _ _ _ q99 q96 q103) q105 :);
                                                          have q168 := (Tropic.X.D.plus q6 true q19 q74 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q59 q157) q157 q106 q165 q167 :); have q169 := (Tropic.X.D.doneNeg _ _ _ _ _ q168
                                                          (Tropic.X.NF.atom q6 q19) q145 :); (@Iff.mp (0 < q19) (¬Tropic.Good q6 true true q19) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q19) (@And.left _ _ (@Q_large _)) q169 :) :);
                                                          have q174 := (fun (q51 : Tropic.Good q6 false false q17) => have q172 := (Iff.mpr (Tropic.Step.inv_good q6 q17 q21 rfl false false) q51 :); (Tropic.Step.cmp_link _ _ _ _
                                                          (Classical.byContradiction q171) q115 q172 :) :); have q175 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q24 9 q17 13 rfl rfl) _ _ (Tropic.spot_intro q6 q24 10 q21 13 rfl rfl)
                                                          (@Eq.refl (Hy ℝ) q21) q174 :); have q176 := (Tropic.Mag.ofUnit _ _ q28 _ (Tropic.Mag.negUnit _ _ _ q175) :); have q185 := (fun (q50 : Tropic.Promo q6 true q19 q17) =>
                                                          have q178 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q24 q28 _ (@Tropic.Mag.weak q6 q24 q28 q28 q20 _ (Tropic.spot_intro q6 q24 7 q20 13 rfl rfl) q19 _
                                                          (Tropic.spot_intro q6 q24 8 q19 13 rfl rfl) (Tropic.Step.cost_ub _ _ q129) q124 (Tropic.Mag.rootMark q6 q28)) 2) _ (@Tropic.Mag.plus q6 q24 q28 _
                                                          (@Tropic.Mag.weak q6 q24 q28 q28 q19 _ (Tropic.spot_intro q6 q24 8 q19 13 rfl rfl) q17 _ (Tropic.spot_intro q6 q24 9 q17 13 rfl rfl) (@Tropic.Step.promo_cmp q6 q19 q17 _ q50) q115
                                                          (Tropic.Mag.rootMark q6 q28)) _ (@Tropic.Mag.weak q6 q24 q28 q28 q19 _ (Tropic.spot_intro q6 q24 8 q19 13 rfl rfl) q21 _ (Tropic.spot_intro q6 q24 10 q21 13 rfl rfl)
                                                          (Classical.byContradiction q171) q115 (Tropic.Mag.rootMark q6 q28))) :); have q179 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q176 _ q177) _ q178 :);
                                                          have q180 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q24 7 q20 13 rfl rfl) _ q179 (@Tropic.checked q6 q24 _ 13 rfl (@Eq.refl Bool true)) :);
                                                          have q181 := (Tropic.Mag.marked q6 q24 q28 q19 (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.spot_intro q6 q24 7 q20 13 rfl rfl) q180 :); have q182 := (Tropic.Mag.plus _ _ _ _
                                                          (Tropic.Mag.ofUnit _ _ q28 _ q34) _ (Tropic.Mag.plus _ _ _ _ q181 _ q121) :); have q184 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) _ _
                                                          (Tropic.spot_intro q6 q24 8 q19 13 rfl rfl) q126 q11 _ q182 q183 :); (Tropic.Mag.finish _ _ q184 :) :); have q187 := (Tropic.X.D.lack q6 q19 true q17 (@Cash.Proof.leaf (Hy ℝ)
                                                          (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q186) (Tropic.X.NF.atom q6 q17) q185 :); have q214 := (fun (q49 : ¬Tropic.Promo q6 true q19 q18) => have q195 := (Tropic.X.D.lack q6 q19 true q18
                                                          (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q191 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q186)) q194 q49 :); have q200 := (Tropic.X.D.plus _ _ _ _ _ _
                                                          (Tropic.X.D.negate _ _ _ _ _ q187 q188) (Tropic.X.D.negate _ _ _ _ _ q195 q197) q199 :); have q211 := (Tropic.X.D.plus _ _ _ _ _ _ q200
                                                          (Tropic.X.D.plus _ _ _ _ _ _ q149 q206 q209) q210 :); have q212 := (Tropic.X.D.doneNeg _ _ _ _ _ q211 (Tropic.X.NF.atom q6 q19) q145 :); (@Iff.mp (0 < q19)
                                                          (¬Tropic.Good q6 true true q19) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q19) (@And.left _ _ (@Q_large _)) q212 :) :); have q215 := (Tropic.Step.promo_cmp _ _ _ _
                                                          (Classical.byContradiction q214) :); have q216 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 6 q18 13 rfl rfl) _ _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) q48
                                                          (Tropic.Step.cmp_link _ q28 _ _ q215 q115) _ (@Tropic.Mag.plus q6 q24 q14 _ q119 _ (@Tropic.Mag.plus q6 q24 q14 _ q130 _ (@Tropic.Mag.weak q6 q24 q14 q28 q19 _
                                                          (Tropic.spot_intro q6 q24 8 q19 13 rfl rfl) q18 _ (Tropic.spot_intro q6 q24 6 q18 13 rfl rfl) q215 q115 (Tropic.Mag.twoMark q6 q14)))) (@Tropic.checked q6 q24 _ 13 rfl
                                                          (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q43 q216) :)
                                                        exact Classical.byContradiction q218), by (set_option backward.isDefEq.respectTransparency false in
                                                                                                   rename_i qi1 qi2
                                                                                                   have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 9) 50 rfl)
                                                                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                   let q5 := Ej 9
                                                                                                   let q6 := Tropic.Step.one q4
                                                                                                   have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Ej 50) q6) (@Iff.refl _) q2
                                                                                                   let q8 := Scale.v z.G
                                                                                                   have q9 := Tropic.Step.cmp_link q4 q8 (Ej 50) q6 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                                                                   let q10 := Ej 7
                                                                                                   let q11 := Tropic.Mag.join q4 (Ej 0) q10
                                                                                                   let q12 := Ej 8
                                                                                                   let q13 := Tropic.Mag.join q4 q11 q12
                                                                                                   let q14 := Tropic.Mag.join q4 (Tropic.Mag.join q4 q13 q5) q8
                                                                                                   have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q14)
                                                                                                   have q16 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                                                                                                   let q17 := Scale.R.val (Scale.res z.G q10)
                                                                                                   let q18 := q10 - q17
                                                                                                   let q19 := Scale.R.val (Scale.res z.G q12)
                                                                                                   let q20 := Tropic.Op.inv q4 q17
                                                                                                   let q21 := Scale.R.val (Slip.width x)
                                                                                                   let q22 := q12 - q19
                                                                                                   let q23 := Scale.R.val (Scale.res z.G q5)
                                                                                                   let q24 := q5 - q23
                                                                                                   have q25 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6)
                                                                                                                                         fun h => q10) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q10) fun h => q12)) (Tropic.fork q4 5
                                                                                                                                         (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => q5) (Tropic.fork q4 6 (fun h =>
                                                                                                                                         Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => Ej 50) fun h => q18)))) (Tropic.fork q4 12
                                                                                                     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q19) fun h => Tropic.Op.inv q4 q19) (Tropic.fork q4 11 (fun h => q17) fun h => q20))
                                                                                                     (Tropic.fork q4 14 (Tropic.fork q4 13 (fun h => q21) fun h => q22) (Tropic.fork q4 15 (fun h => q23) (Tropic.fork q4 16 (fun h =>
                                                                                                     Tropic.Op.inv q4 q23) fun h => q24)))) }) 2 (Tropic.Step.cost q4 q10) 19 rfl rfl
                                                                                                   have q26 := Tropic.Mag.marked _ _ _ _ _ q25 (Tropic.Mag.rightMark _ _ _ _ q16)
                                                                                                   have q27 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 7 rfl)
                                                                                                   have q28 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) q10 q6) (@Iff.refl _) q27
                                                                                                   let q29 := Tropic.Step.two q4
                                                                                                   have q30 := Tropic.Mag.weak _ _ _ q29 _ _ (@Tropic.spot_intro q4 _ 1 q10 19 rfl rfl) _ _ q25 (Tropic.Step.cost_lb q4 q10)
                                                                                                     (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.twoMark q4 q14)
                                                                                                   have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q6 19 rfl rfl))) _
                                                                                                     (Tropic.Mag.plus _ _ _ _ q26 _ q30)
                                                                                                   have q32 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6)
                                                                                                                                         fun h => q10) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q10) fun h => q12)) (Tropic.fork q4 5
                                                                                                                                         (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => q5) (Tropic.fork q4 6 (fun h =>
                                                                                                                                         Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => Ej 50) fun h => q18)))) (Tropic.fork q4 12
                                                                                                     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q19) fun h => Tropic.Op.inv q4 q19) (Tropic.fork q4 11 (fun h => q17) fun h => q20))
                                                                                                     (Tropic.fork q4 14 (Tropic.fork q4 13 (fun h => q21) fun h => q22) (Tropic.fork q4 15 (fun h => q23) (Tropic.fork q4 16 (fun h =>
                                                                                                     Tropic.Op.inv q4 q23) fun h => q24)))) }) 0 q6 19 rfl rfl
                                                                                                   have q33 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6)
                                                                                                                                         fun h => q10) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q10) fun h => q12)) (Tropic.fork q4 5
                                                                                                                                         (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => q5) (Tropic.fork q4 6 (fun h =>
                                                                                                                                         Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => Ej 50) fun h => q18)))) (Tropic.fork q4 12
                                                                                                     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q19) fun h => Tropic.Op.inv q4 q19) (Tropic.fork q4 11 (fun h => q17) fun h => q20))
                                                                                                     (Tropic.fork q4 14 (Tropic.fork q4 13 (fun h => q21) fun h => q22) (Tropic.fork q4 15 (fun h => q23) (Tropic.fork q4 16 (fun h =>
                                                                                                     Tropic.Op.inv q4 q23) fun h => q24)))) }) 1 q10 19 rfl rfl
                                                                                                   have q34 := Tropic.checked q4 ({ base := 19, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6)
                                                                                                                                      fun h => q10) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q10) fun h => q12)) (Tropic.fork q4 5
                                                                                                                                      (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => q5) (Tropic.fork q4 6 (fun h =>
                                                                                                                                      Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => Ej 50) fun h => q18)))) (Tropic.fork q4 12
                                                                                                     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q19) fun h => Tropic.Op.inv q4 q19) (Tropic.fork q4 11 (fun h => q17) fun h => q20))
                                                                                                     (Tropic.fork q4 14 (Tropic.fork q4 13 (fun h => q21) fun h => q22) (Tropic.fork q4 15 (fun h => q23) (Tropic.fork q4 16 (fun h =>
                                                                                                     Tropic.Op.inv q4 q23) fun h => q24)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap
                                                                                                     (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                     (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                     (Nat.pow 19 1))))))) 19 rfl rfl
                                                                                                   have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q33 q28 q9 _ q31 q34
                                                                                                   have q36 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 7) 8 rfl)
                                                                                                   have q37 := @Iff.mp _ (¬Tropic.Cmp q4 q10 q12 q6) (@Iff.refl _) q36
                                                                                                   have q38 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6)
                                                                                                                                         fun h => q10) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q10) fun h => q12)) (Tropic.fork q4 5
                                                                                                                                         (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => q5) (Tropic.fork q4 6 (fun h =>
                                                                                                                                         Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => Ej 50) fun h => q18)))) (Tropic.fork q4 12
                                                                                                     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q19) fun h => Tropic.Op.inv q4 q19) (Tropic.fork q4 11 (fun h => q17) fun h => q20))
                                                                                                     (Tropic.fork q4 14 (Tropic.fork q4 13 (fun h => q21) fun h => q22) (Tropic.fork q4 15 (fun h => q23) (Tropic.fork q4 16 (fun h =>
                                                                                                     Tropic.Op.inv q4 q23) fun h => q24)))) }) 3 q12 19 rfl rfl
                                                                                                   have q39 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6)
                                                                                                                                         fun h => q10) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q10) fun h => q12)) (Tropic.fork q4 5
                                                                                                                                         (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => q5) (Tropic.fork q4 6 (fun h =>
                                                                                                                                         Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => Ej 50) fun h => q18)))) (Tropic.fork q4 12
                                                                                                     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q19) fun h => Tropic.Op.inv q4 q19) (Tropic.fork q4 11 (fun h => q17) fun h => q20))
                                                                                                     (Tropic.fork q4 14 (Tropic.fork q4 13 (fun h => q21) fun h => q22) (Tropic.fork q4 15 (fun h => q23) (Tropic.fork q4 16 (fun h =>
                                                                                                     Tropic.Op.inv q4 q23) fun h => q24)))) }) 4 (Tropic.Step.cost q4 q12) 19 rfl rfl
                                                                                                   have q40 := Tropic.Mag.weak _ _ _ q29 _ _ q38 _ _ q39 (Tropic.Step.cost_lb q4 q12) (Tropic.Step.cmp_z _ _ _ _ q37)
                                                                                                     (Tropic.Mag.twoMark q4 q14)
                                                                                                   have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ q14 q12 _ (@Tropic.spot_intro q4 _ 4 _ 19 rfl rfl)
                                                                                                     (@Tropic.Mag.rightMark q4 q14 q11 q12 (Tropic.Mag.leftMark _ _ _ _ q15))) _ q40
                                                                                                   have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q14 _ (@Tropic.Mag.ofOne q4 _ _ q32)) _ q41
                                                                                                   have q43 := Tropic.checked q4 ({ base := 19, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6)
                                                                                                                                      fun h => q10) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q10) fun h => q12)) (Tropic.fork q4 5
                                                                                                                                      (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => q5) (Tropic.fork q4 6 (fun h =>
                                                                                                                                      Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => Ej 50) fun h => q18)))) (Tropic.fork q4 12
                                                                                                     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q19) fun h => Tropic.Op.inv q4 q19) (Tropic.fork q4 11 (fun h => q17) fun h => q20))
                                                                                                     (Tropic.fork q4 14 (Tropic.fork q4 13 (fun h => q21) fun h => q22) (Tropic.fork q4 15 (fun h => q23) (Tropic.fork q4 16 (fun h =>
                                                                                                     Tropic.Op.inv q4 q23) fun h => q24)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap
                                                                                                     (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                     (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                     (Nat.pow 19 3))))))) 19 rfl rfl
                                                                                                   have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q38 q37 q9 _ q42 q43
                                                                                                   have q45 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 8) 9 rfl)
                                                                                                   have q46 := @Iff.mp _ (¬Tropic.Cmp q4 q12 q5 q6) (@Iff.refl _) q45
                                                                                                   have q47 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6)
                                                                                                                                         fun h => q10) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q10) fun h => q12)) (Tropic.fork q4 5
                                                                                                                                         (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => q5) (Tropic.fork q4 6 (fun h =>
                                                                                                                                         Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => Ej 50) fun h => q18)))) (Tropic.fork q4 12
                                                                                                     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q19) fun h => Tropic.Op.inv q4 q19) (Tropic.fork q4 11 (fun h => q17) fun h => q20))
                                                                                                     (Tropic.fork q4 14 (Tropic.fork q4 13 (fun h => q21) fun h => q22) (Tropic.fork q4 15 (fun h => q23) (Tropic.fork q4 16 (fun h =>
                                                                                                     Tropic.Op.inv q4 q23) fun h => q24)))) }) 5 q5 19 rfl rfl
                                                                                                   have q48 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6)
                                                                                                                                         fun h => q10) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q10) fun h => q12)) (Tropic.fork q4 5
                                                                                                                                         (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => q5) (Tropic.fork q4 6 (fun h =>
                                                                                                                                         Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => Ej 50) fun h => q18)))) (Tropic.fork q4 12
                                                                                                     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q19) fun h => Tropic.Op.inv q4 q19) (Tropic.fork q4 11 (fun h => q17) fun h => q20))
                                                                                                     (Tropic.fork q4 14 (Tropic.fork q4 13 (fun h => q21) fun h => q22) (Tropic.fork q4 15 (fun h => q23) (Tropic.fork q4 16 (fun h =>
                                                                                                     Tropic.Op.inv q4 q23) fun h => q24)))) }) 6 (Tropic.Step.cost q4 q5) 19 rfl rfl
                                                                                                   have q49 := Tropic.Mag.weak _ _ _ q29 _ _ q47 _ _ q48 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.twoMark q4 q14)
                                                                                                   have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ q14 q5 _ (@Tropic.spot_intro q4 _ 6 _ 19 rfl rfl)
                                                                                                     (@Tropic.Mag.rightMark q4 q14 q13 q5 q15)) _ q49
                                                                                                   have q51 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q14 _ (@Tropic.Mag.ofOne q4 _ _ q32)) _ q50
                                                                                                   have q52 := Tropic.checked q4 ({ base := 19, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6)
                                                                                                                                      fun h => q10) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q10) fun h => q12)) (Tropic.fork q4 5
                                                                                                                                      (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => q5) (Tropic.fork q4 6 (fun h =>
                                                                                                                                      Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => Ej 50) fun h => q18)))) (Tropic.fork q4 12
                                                                                                     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q19) fun h => Tropic.Op.inv q4 q19) (Tropic.fork q4 11 (fun h => q17) fun h => q20))
                                                                                                     (Tropic.fork q4 14 (Tropic.fork q4 13 (fun h => q21) fun h => q22) (Tropic.fork q4 15 (fun h => q23) (Tropic.fork q4 16 (fun h =>
                                                                                                     Tropic.Op.inv q4 q23) fun h => q24)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap
                                                                                                     (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                     (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                     (Nat.pow 19 5))))))) 19 rfl rfl
                                                                                                   have q53 := Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q47 q46 q9 _ q51 q52
                                                                                                   have q54 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q35 q44) q53
                                                                                                   have q55 := Tropic.Mag.joinOut _ _ _ _ q54 (@Tropic.Mag.forceOut q4 _ q14 q5 q6 _ q32 _ _ (@Tropic.spot_intro q4 _ 7 _ 19 rfl rfl) q7 q9 _
                                                                                                     (@Tropic.Mag.weak q4 _ q14 q8 _ _ (@Tropic.spot_intro q4 _ 7 _ 19 rfl rfl) q6 _ q32 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                                                                     (@Tropic.Mag.rightMark q4 q14 _ q8 (Tropic.Mag.rootMark q4 q14))) (@Tropic.checked q4 _ _ 19 rfl rfl))
                                                                                                   have q58 := fun (q56 : ¬Tropic.Cmp q4 q8 q10 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q4 q14 _ q8 q55
                                                                                                     (@Tropic.Mag.forceOut q4 _ q14 q8 q6 _ q32 q10 _ q33 q56 q9 _ q31 q34))
                                                                                                   have q59 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q10) (Classical.byContradiction q58)
                                                                                                   have q60 := @Iff.mp _ (¬Tropic.Cmp q4 q8 q6 q18) (@Iff.refl _) q59
                                                                                                   let q63 := Q 510000000
                                                                                                   have q64 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q63)) (Tropic.Op.eqSub q4 (Ej 0) q63) (And.left (And.right
                                                                                                     (Ej_trigger 0)))
                                                                                                   have q65 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q63 (nat_lit 1) (@Cash.Proof.eps
                                                                                                     (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                   have q66 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                                                                                     (Tropic.X.NF.setup q4) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                                                                   have q67 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q65 q66
                                                                                                   have q68 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) q63) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 q63) q67
                                                                                                   have q69 := Tropic.X.D.good _ _ q63 _ _ _ q68 (Tropic.Step.of_zero _ _ false q64)
                                                                                                   let q70 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                                                                                                   have q71 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                   have q72 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                                                                                     (Tropic.X.NF.setup q4) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                                                                   have q73 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q71 q72
                                                                                                   have q74 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) q10) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 q10) q73
                                                                                                   have q75 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) q10)) (Tropic.Op.leSub q4 (Ej 0) q10) (@And.left _ _
                                                                                                     (@Ej_trigger _))
                                                                                                   have q76 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0) (nat_lit 1)
                                                                                                     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                   have q77 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                                                                                                   have q78 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q76 q71 q77
                                                                                                   have q79 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q63 _ _ _ q74 q75) q78
                                                                                                   let q80 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q70
                                                                                                   have q81 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) q80
                                                                                                   have q82 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q76 q81
                                                                                                   have q83 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                                                                                     (Tropic.X.NF.setup q4) q63 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) q80
                                                                                                   have q84 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q82 q83
                                                                                                   have q86 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                   have q87 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                                                                                     (Tropic.X.NF.setup q4) q63 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                                                                   have q88 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q71 q87
                                                                                                   have q92 := fun (q62 : ¬Tropic.Promo q4 true q63 q10) => have q85 := (Tropic.X.D.lack q4 q63 true q10 q80 (Tropic.X.NF.atom q4 q10) q62 :);
                                                                                                     have q89 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q85 q86) (Tropic.X.D.plus _ _ _ _ _ _ q69 q79 q84) q88 :);
                                                                                                     have q90 := (Tropic.X.D.doneNeg _ _ _ _ _ q89 (Tropic.X.NF.atom q4 q63) q65 :);
                                                                                                     (@Iff.mp (0 < q63) (¬Tropic.Good q4 true true q63) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q63) (@And.left _ _ (@Q_large _)) q90 :)
                                                                                                   have q96 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q13)
                                                                                                   have q97 := Tropic.Mag.marked _ _ _ _ _ q25 (Tropic.Mag.rightMark _ _ _ _ q96)
                                                                                                   have q98 := Tropic.Mag.plus _ _ _ _ q97 _ (@Tropic.Mag.weak q4 _ q13 q29 q10 _ q33 _ _ q25 (Tropic.Step.cost_lb q4 q10)
                                                                                                     (Tropic.Step.cmp_z _ _ _ _ q28) (@Tropic.Mag.twoMark q4 q13))
                                                                                                   have q99 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q13 _ (@Tropic.Mag.ofOne q4 _ _ q32)) _ q98
                                                                                                   have q100 := Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q33 q28 q9 _ q99 q34
                                                                                                   have q101 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q13 _ (@Tropic.Mag.ofOne q4 _ _ q32)) _ (@Tropic.Mag.plus q4 _ q13 _
                                                                                                     (@Tropic.Mag.marked q4 _ q13 q12 _ q39 (@Tropic.Mag.rightMark q4 q13 q11 q12 (Tropic.Mag.rootMark q4 q13))) _
                                                                                                     (@Tropic.Mag.weak q4 _ q13 q29 q12 _ q38 _ _ q39 (Tropic.Step.cost_lb q4 q12) (Tropic.Step.cmp_z _ _ _ _ q37)
                                                                                                     (@Tropic.Mag.twoMark q4 q13)))
                                                                                                   have q102 := Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q38 q37 q9 _ q101 q43
                                                                                                   have q104 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6)
                                                                                                                                          fun h => q10) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q10) fun h => q12)) (Tropic.fork q4 5
                                                                                                                                          (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => q5) (Tropic.fork q4 6 (fun h =>
                                                                                                                                          Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => Ej 50) fun h => q18)))) (Tropic.fork q4 12
                                                                                                     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q19) fun h => Tropic.Op.inv q4 q19) (Tropic.fork q4 11 (fun h => q17) fun h => q20))
                                                                                                     (Tropic.fork q4 14 (Tropic.fork q4 13 (fun h => q21) fun h => q22) (Tropic.fork q4 15 (fun h => q23) (Tropic.fork q4 16 (fun h =>
                                                                                                     Tropic.Op.inv q4 q23) fun h => q24)))) }) 11 q17 19 rfl rfl
                                                                                                   have q105 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6)
                                                                                                                                          fun h => q10) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q10) fun h => q12)) (Tropic.fork q4 5
                                                                                                                                          (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => q5) (Tropic.fork q4 6 (fun h =>
                                                                                                                                          Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => Ej 50) fun h => q18)))) (Tropic.fork q4 12
                                                                                                     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q19) fun h => Tropic.Op.inv q4 q19) (Tropic.fork q4 11 (fun h => q17) fun h => q20))
                                                                                                     (Tropic.fork q4 14 (Tropic.fork q4 13 (fun h => q21) fun h => q22) (Tropic.fork q4 15 (fun h => q23) (Tropic.fork q4 16 (fun h =>
                                                                                                     Tropic.Op.inv q4 q23) fun h => q24)))) }) 12 q20 19 rfl rfl
                                                                                                   have q112 := fun (q110 : ¬Tropic.Cmp q4 q8 q5 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q4 q14 _ q8 q55
                                                                                                     (@Tropic.Mag.forceOut q4 _ q14 q8 q6 _ q32 q5 _ q47 q110 q9 _ q51 q52))
                                                                                                   have q113 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q5) (Classical.byContradiction q112)
                                                                                                   have q114 := @Iff.mp _ (¬Tropic.Cmp q4 q8 q6 q24) (@Iff.refl _) q113
                                                                                                   have q118 := fun (q109 : Tropic.Cmp q4 q29 q5 q24) => have q115 := (Tropic.Step.cmp_link _ _ _ _ q109 (Tropic.Step.cmp_z _ _ _ _ q46) :);
                                                                                                     have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 17 q24 19 rfl rfl) _ _ q32 q114 q115 _ (@Tropic.Mag.plus q4 _ q14 _
                                                                                                     (@Tropic.Mag.strong q4 _ q14 q12 q6 _ q32 q5 _ q47 q46 q9) _ (@Tropic.Mag.weak q4 _ q14 q29 q5 _ q47 q24 _
                                                                                                     (@Tropic.spot_intro q4 _ 17 q24 19 rfl rfl) q109 (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.twoMark q4 q14)))
                                                                                                     (@Tropic.checked q4 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q55 q116) :)
                                                                                                   have q119 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q23 (nat_lit 1) (@Cash.Proof.eps
                                                                                                     (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                   have q120 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                                                                                                     (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                                                                   have q121 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q119 q120
                                                                                                   have q122 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q5 q23) (Tropic.X.NF.atom q4 q5) (Tropic.X.NF.atom q4 q23) q121
                                                                                                   have q123 := Tropic.X.D.small q4 false q5 false q24 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ)
                                                                                                     (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                                                                     (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5
                                                                                                     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))) q122 q118
                                                                                                   have q125 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q23 (nat_lit 1) (@Cash.Proof.eps
                                                                                                     (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                   have q126 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q125 q120
                                                                                                   have q128 := fun (q108 : ¬Tropic.Cmp q4 q29 q5 q23) => have q124 := (Tropic.X.D.small q4 false q5 false q23 (@Cash.Proof.leaf (Hy ℝ)
                                                                                                     (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                                                                     (Tropic.X.NF.setup q4)))) (Tropic.X.NF.atom q4 q23) q108 :); have q127 := (Tropic.X.D.donePos _ _ _ _
                                                                                                     (Tropic.X.D.plus _ _ _ _ _ _ q124 q123 q126) (Tropic.X.NF.atom q4 q5) :); (Tropic.Step.cmp_z _ _ _ _ q46 q127 :)
                                                                                                   have q129 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q128) (Tropic.Step.cmp_z _ _ _ _ q46)
                                                                                                   have q130 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6)
                                                                                                                                          fun h => q10) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q10) fun h => q12)) (Tropic.fork q4 5
                                                                                                                                          (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => q5) (Tropic.fork q4 6 (fun h =>
                                                                                                                                          Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => Ej 50) fun h => q18)))) (Tropic.fork q4 12
                                                                                                     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q19) fun h => Tropic.Op.inv q4 q19) (Tropic.fork q4 11 (fun h => q17) fun h => q20))
                                                                                                     (Tropic.fork q4 14 (Tropic.fork q4 13 (fun h => q21) fun h => q22) (Tropic.fork q4 15 (fun h => q23) (Tropic.fork q4 16 (fun h =>
                                                                                                     Tropic.Op.inv q4 q23) fun h => q24)))) }) 15 q23 19 rfl rfl
                                                                                                   have q131 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6)
                                                                                                                                          fun h => q10) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q10) fun h => q12)) (Tropic.fork q4 5
                                                                                                                                          (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => q5) (Tropic.fork q4 6 (fun h =>
                                                                                                                                          Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => Ej 50) fun h => q18)))) (Tropic.fork q4 12
                                                                                                     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q19) fun h => Tropic.Op.inv q4 q19) (Tropic.fork q4 11 (fun h => q17) fun h => q20))
                                                                                                     (Tropic.fork q4 14 (Tropic.fork q4 13 (fun h => q21) fun h => q22) (Tropic.fork q4 15 (fun h => q23) (Tropic.fork q4 16 (fun h =>
                                                                                                     Tropic.Op.inv q4 q23) fun h => q24)))) }) 16 (Tropic.Op.inv q4 q23) 19 rfl rfl
                                                                                                   have q132 := Tropic.Mag.ofInv _ _ _ _ q130 _ _ q131 (@Eq.refl (Hy ℝ) (Tropic.Op.inv q4 q23)) q129
                                                                                                   have q133 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q132)
                                                                                                   have q140 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ q11 q10 _ q25 (@Tropic.Mag.rightMark q4 q11 _ q10
                                                                                                     (@Tropic.Mag.rootMark q4 q11))) _ (@Tropic.Mag.weak q4 _ q11 q29 q10 _ q33 _ _ q25 (Tropic.Step.cost_lb q4 q10)
                                                                                                     (Tropic.Step.cmp_z _ _ _ _ q28) (@Tropic.Mag.twoMark q4 q11))
                                                                                                   have q141 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q11 _ (@Tropic.Mag.ofOne q4 _ _ q32)) _ q140
                                                                                                   have q142 := Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q33 q28 q9 _ q141 q34
                                                                                                   have q145 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q12 (nat_lit 1) (@Cash.Proof.eps
                                                                                                     (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                   have q146 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q145 q72
                                                                                                   have q147 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) q12) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 q12) q146
                                                                                                   have q148 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) q12)) (Tropic.Op.leSub q4 (Ej 0) q12) (@And.left _ _
                                                                                                     (@Ej_trigger _))
                                                                                                   have q149 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q76 q145 q77
                                                                                                   have q150 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q63 _ _ _ q147 q148) q149
                                                                                                   have q151 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q76 q87
                                                                                                   have q152 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                                                                                     (Tropic.X.NF.setup q4) q63 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4)
                                                                                                     (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                                                                   have q153 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q151 q152
                                                                                                   have q154 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q12 (nat_lit 1) (@Cash.Proof.eps
                                                                                                     (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                   have q156 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q145 q87
                                                                                                   have q160 := fun (q144 : ¬Tropic.Promo q4 true q63 q12) => have q155 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q4 q63 _ q12 _
                                                                                                     (Tropic.X.NF.atom q4 q12) q144) q154 :); have q157 := (Tropic.X.D.plus _ _ _ _ _ _ q155
                                                                                                     (Tropic.X.D.plus _ _ _ _ _ _ q69 q150 q153) q156 :); have q158 := (Tropic.X.D.doneNeg _ _ _ _ _ q157 (Tropic.X.NF.atom q4 q63) q65 :);
                                                                                                     (@Iff.mp (0 < q63) (¬Tropic.Good q4 true true q63) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q63) (@And.left _ _ (@Q_large _)) q158 :)
                                                                                                   have q164 := fun (q162 : ¬Tropic.Cmp q4 q8 q12 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q4 q14 _ q8 q55
                                                                                                     (@Tropic.Mag.forceOut q4 _ q14 q8 q6 _ q32 q12 _ q38 q162 q9 _ q42 q43))
                                                                                                   have q165 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q12) (Classical.byContradiction q164)
                                                                                                   have q166 := @Iff.mp _ (¬Tropic.Cmp q4 q8 q6 q22) (@Iff.refl _) q165
                                                                                                   have q170 := fun (q161 : Tropic.Promo q4 true q12 q22) => have q167 := (Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.promo_cmp _ _ _ _ q161)
                                                                                                     (Tropic.Step.cmp_z _ _ _ _ q37) :); have q168 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                     (@Tropic.spot_intro q4 _ 14 q22 19 rfl rfl) _ _ q32 q166 q167 _ (@Tropic.Mag.plus q4 _ q14 _
                                                                                                     (@Tropic.Mag.strong q4 _ q14 q10 q6 _ q32 q12 _ q38 q37 q9) _ (@Tropic.Mag.weak q4 _ q14 q29 q12 _ q38 q22 _
                                                                                                     (@Tropic.spot_intro q4 _ 14 q22 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q161) (Tropic.Step.cmp_z _ _ _ _ q37)
                                                                                                     (Tropic.Mag.twoMark q4 q14))) (@Tropic.checked q4 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q55 q168) :)
                                                                                                   have q171 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) (@Cash.Proof.eps
                                                                                                     (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                   have q172 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                                                                                                     (Hy ℝ) (Tropic.X.NF.setup q4) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                                                                   have q173 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q171 q172
                                                                                                   have q174 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q12 q19) (Tropic.X.NF.atom q4 q12) (Tropic.X.NF.atom q4 q19) q173
                                                                                                   have q175 := Tropic.X.D.lack q4 q12 true q22 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4)
                                                                                                     (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                                                                     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q12 (nat_lit 1) (@Cash.Proof.eps
                                                                                                     (Hy ℝ) (Tropic.X.NF.setup q4))))) q174 q170
                                                                                                   have q176 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q171 q154 q77
                                                                                                   have q178 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) (@Cash.Proof.eps
                                                                                                     (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                   have q179 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                                                                                     (Hy ℝ) (Tropic.X.NF.setup q4) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                                                                   have q180 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q171 q179
                                                                                                   have q184 := fun (q143 : ¬Tropic.Cmp q4 q29 q12 q19) => have q177 := (Tropic.X.D.small q4 true q12 true q19 (@Cash.Proof.leaf (Hy ℝ)
                                                                                                     (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                                                                     (Tropic.X.NF.setup q4)))) (Tropic.X.NF.atom q4 q19) q143 :); have q181 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                                                     (Tropic.X.D.negate _ _ _ _ _ q177 q178) (Tropic.X.D.negate _ _ _ _ _ q175 q176) q180 :); have q182 := (Tropic.X.D.doneNeg _ _ _ _ _ q181
                                                                                                     (Tropic.X.NF.atom q4 q12) q145 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q160) q182 :)
                                                                                                   have q185 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q184) (Tropic.Step.cmp_z _ _ _ _ q37)
                                                                                                   have q186 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6)
                                                                                                                                          fun h => q10) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q10) fun h => q12)) (Tropic.fork q4 5
                                                                                                                                          (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => q5) (Tropic.fork q4 6 (fun h =>
                                                                                                                                          Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => Ej 50) fun h => q18)))) (Tropic.fork q4 12
                                                                                                     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q19) fun h => Tropic.Op.inv q4 q19) (Tropic.fork q4 11 (fun h => q17) fun h => q20))
                                                                                                     (Tropic.fork q4 14 (Tropic.fork q4 13 (fun h => q21) fun h => q22) (Tropic.fork q4 15 (fun h => q23) (Tropic.fork q4 16 (fun h =>
                                                                                                     Tropic.Op.inv q4 q23) fun h => q24)))) }) 9 q19 19 rfl rfl
                                                                                                   have q187 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6)
                                                                                                                                          fun h => q10) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q10) fun h => q12)) (Tropic.fork q4 5
                                                                                                                                          (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => q5) (Tropic.fork q4 6 (fun h =>
                                                                                                                                          Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => Ej 50) fun h => q18)))) (Tropic.fork q4 12
                                                                                                     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q19) fun h => Tropic.Op.inv q4 q19) (Tropic.fork q4 11 (fun h => q17) fun h => q20))
                                                                                                     (Tropic.fork q4 14 (Tropic.fork q4 13 (fun h => q21) fun h => q22) (Tropic.fork q4 15 (fun h => q23) (Tropic.fork q4 16 (fun h =>
                                                                                                     Tropic.Op.inv q4 q23) fun h => q24)))) }) 10 (Tropic.Op.inv q4 q19) 19 rfl rfl
                                                                                                   have q188 := Tropic.Mag.ofInv _ _ _ _ q186 _ _ q187 (@Eq.refl (Hy ℝ) (Tropic.Op.inv q4 q19)) q185
                                                                                                   have q189 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q188)
                                                                                                   have q190 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q11 _ (@Tropic.Mag.ofOne q4 _ _ q32)) _ q189
                                                                                                   let q203 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                                                                                                   let q204 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q203) q80
                                                                                                   have q205 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q203 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                   have q206 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q205 q81
                                                                                                   have q207 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q10 q17) (Tropic.X.NF.atom q4 q10) (Tropic.X.NF.atom q4 q17) q206
                                                                                                   have q208 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q203)
                                                                                                   have q209 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q71 q208
                                                                                                   have q220 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Tropic.Op.inv q4 q19)
                                                                                                     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                   have q221 := Tropic.Op.subRow q4 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1)
                                                                                                     (Scale.R.val (tier z 8))) q21
                                                                                                   have q222 := Tropic.Op.scaleMul _ _ _ (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1)
                                                                                                     (Scale.R.val (tier z 8))) _ _ (Tropic.Op.divRow q4 q6 q19) (Tropic.Op.oneRow q4)
                                                                                                   have q223 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Tropic.Op.inv q4 q19) (nat_lit 1)
                                                                                                     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                                                                                                   have q224 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q223 (@Eq.refl Bool true)
                                                                                                   have q225 := Tropic.X.NF.scale q4 (Tropic.Op.inv q4 q19) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
                                                                                                     (@Scale.R.val z.G 1) (Scale.R.val (tier z 8))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                                                                                     (Tropic.X.NF.setup q4) (Tropic.Op.inv q4 q19) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ)
                                                                                                     (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Tropic.Op.inv q4 q19) (nat_lit 1) (@Cash.Proof.eps
                                                                                                     (Hy ℝ) (Tropic.X.NF.setup q4)))) 0 1 0 0 (@Eq.refl Bool true) q222 (Tropic.X.NF.atom q4 (Tropic.Op.inv q4 q19)) q224
                                                                                                   let q226 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                                                                                                   have q227 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q226 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                   have q228 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                                                                                                     (Hy ℝ) (Tropic.X.NF.setup q4) (Tropic.Op.inv q4 q19) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                                                                   have q229 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q227 q228
                                                                                                   have q230 := Tropic.X.NF.sub _ _ _ _ _ _ _ q221 q225 (Tropic.X.NF.atom q4 q21) q229
                                                                                                   have q235 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Tropic.Op.inv q4 q19)
                                                                                                     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                   have q236 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q226)
                                                                                                   have q237 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q235 q236
                                                                                                   have q242 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q226 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                   let q243 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q20 (nat_lit 1)
                                                                                                     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                                                                                                   have q244 := Tropic.Op.subRow q4 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1)
                                                                                                     (Scale.R.val (tier z 7))) q21
                                                                                                   have q245 := Tropic.Op.scaleMul _ _ _ (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1)
                                                                                                     (Scale.R.val (tier z 7))) _ _ (Tropic.Op.divRow q4 q6 q17) (Tropic.Op.oneRow q4)
                                                                                                   have q246 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q20 (nat_lit 1) (@Cash.Proof.eps
                                                                                                     (Hy ℝ) (Tropic.X.NF.setup q4)))
                                                                                                   have q247 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q246 (@Eq.refl Bool true)
                                                                                                   have q248 := Tropic.X.NF.scale q4 q20 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1)
                                                                                                     (Scale.R.val (tier z 7))) q243 q243 0 1 0 0 (@Eq.refl Bool true) q245 (Tropic.X.NF.atom q4 q20) q247
                                                                                                   have q249 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) q243
                                                                                                   have q250 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q227 q249
                                                                                                   have q251 := Tropic.X.NF.atom q4 q21
                                                                                                   have q252 := Tropic.X.NF.sub ((q4 : Tropic.Kit) :) (((@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
                                                                                                     (@Scale.R.val z.G 1) (Scale.R.val (tier z 7))) : (NSA.Obj.El (fixed ℝ))) :) ((q21 : (NSA.Obj.El (fixed ℝ))) :) (((Scale.R.val
                                                                                                     (1 / tier z 7) - q21) : (NSA.Obj.El (fixed ℝ))) :) ((q243 : (Hy ℝ)) :) (((@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4)
                                                                                                     (⟨1, 0, 0⟩) q226) : (Hy ℝ)) :) (((@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) q243 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4)
                                                                                                     (⟨0, 1, 0⟩) q226)) : (Hy ℝ)) :) q244 q248 q251 q250
                                                                                                   have q253 := Tropic.Op.subRow q4 (Scale.R.val (1 / tier z 7) - q21) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                                                                                                     (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 9)))
                                                                                                   have q254 := Tropic.Op.scaleMul _ _ _ (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1)
                                                                                                     (Scale.R.val (tier z 9))) _ _ (Tropic.Op.divRow q4 q6 q23) (Tropic.Op.oneRow q4)
                                                                                                   have q255 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Tropic.Op.inv q4 q23) (nat_lit 1)
                                                                                                     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                                                                                                   have q256 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q255 (@Eq.refl Bool true)
                                                                                                   have q257 := Tropic.X.NF.scale q4 (Tropic.Op.inv q4 q23) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
                                                                                                     (@Scale.R.val z.G 1) (Scale.R.val (tier z 9))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                                                                                     (Tropic.X.NF.setup q4) (Tropic.Op.inv q4 q23) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ)
                                                                                                     (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Tropic.Op.inv q4 q23) (nat_lit 1) (@Cash.Proof.eps
                                                                                                     (Hy ℝ) (Tropic.X.NF.setup q4)))) 0 1 0 0 (@Eq.refl Bool true) q254 (Tropic.X.NF.atom q4 (Tropic.Op.inv q4 q23)) q256
                                                                                                   have q258 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Tropic.Op.inv q4 q23)
                                                                                                     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                   have q259 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) q243 (@Cash.Proof.leaf (Hy ℝ)
                                                                                                     (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q226))
                                                                                                   have q260 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q258 q259
                                                                                                   have q261 := Tropic.X.NF.sub _ _ _ _ _ _ _ q253 q252 q257 q260
                                                                                                   have q262 := @Iff.mp (Scale.R.val (1 / tier z 7 - Slip.width x) ≤ Scale.R.val (1 / tier z 9)) (@Tropic.Good q4 true true (@Tropic.Op.sub q4
                                                                                                     (Scale.R.val (1 / tier z 7) - q21) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1)
                                                                                                     (Scale.R.val (tier z 9))))) (@Tropic.Op.leSub q4 _ _) (@Iff.mp _ _ (@RTrop.le _ _ _) c)
                                                                                                   have q263 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q20 (nat_lit 1) (@Cash.Proof.eps
                                                                                                     (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                   have q264 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q263 q227 q77
                                                                                                   have q265 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q258 q264 q77
                                                                                                   have q266 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q20 _ _ _ q261 q262) q265
                                                                                                   have q268 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Tropic.Op.inv q4 q23)
                                                                                                     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                   have q269 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ)
                                                                                                     (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                                                                     (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q226))
                                                                                                   have q270 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q258 q269
                                                                                                   have q272 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                                                                                     (Hy ℝ) (Tropic.X.NF.setup q4) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                                                                   have q273 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q227 q272
                                                                                                   have q275 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q20 (nat_lit 1) (@Cash.Proof.eps
                                                                                                     (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                   have q295 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q203 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                   have q296 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q205 q86 q77
                                                                                                   have q298 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q70)
                                                                                                   have q299 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q205 q298
                                                                                                   have q308 := fun (q1 : ¬1 / tier z 8 ≤ Slip.width x) => have q233 := (fun (q231 : @Not (@Tropic.Good q4 true false (@Tropic.Op.sub q4
                                                                                                     (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 8))) q21))) =>
                                                                                                     q1 (@Iff.mpr _ _ (@RTrop.le _ _ _) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q21) (@Tropic.Step.sign_cover q4 _ q231))) :);
                                                                                                     have q234 := (Tropic.X.D.good _ _ q21 _ _ _ q230 (Classical.byContradiction q233) :); have q293 := (fun
                                                                                                     (q93 : Tropic.Promo q4 true q10 q17) => have q103 := (Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.promo_cmp _ _ _ _ q93)
                                                                                                     (Tropic.Step.cmp_z _ _ _ _ q28) :); have q106 := (Tropic.Mag.ofInv _ _ _ _ q104 _ _ q105 (@Eq.refl (Hy ℝ) q20) q103 :);
                                                                                                     have q107 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q13 _ (@Tropic.Mag.ofOne q4 _ _ q32)) _
                                                                                                     (Tropic.Mag.ofUnit _ _ q13 _ q106) :); have q134 := (Tropic.Mag.plus _ _ _ _ q107 _ (Tropic.Mag.plus _ _ _ _ q133 _ q97) :);
                                                                                                     have q191 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q11 _ q106) _ (@Tropic.Mag.marked q4 _ q11 q10 _ q25
                                                                                                     (@Tropic.Mag.rightMark q4 q11 _ q10 (@Tropic.Mag.rootMark q4 q11))) :); have q194 := (fun (q192 : Tropic.Good q4 false false q20) =>
                                                                                                     Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.promo_cmp _ _ _ _ q93) (Tropic.Step.cmp_z _ _ _ _ q28) (@Iff.mp _ _
                                                                                                     (@Tropic.Step.inv_good q4 q17 q20 (@Eq.refl (Hy ℝ) q20) _ _) q192) :); have q240 := (fun (q136 : Tropic.Promo q4 true q20 q21) =>
                                                                                                     have q195 := (Tropic.Mag.weak _ _ _ q29 _ _ q105 _ _ (@Tropic.spot_intro q4 _ 13 q21 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q136) q194
                                                                                                     (Tropic.Mag.twoMark q4 q11) :); have q196 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ q11 q29 q10 _ q33 _ _ q25
                                                                                                     (Tropic.Step.cost_lb q4 q10) (Tropic.Step.cmp_z _ _ _ _ q28) (@Tropic.Mag.twoMark q4 q11)) _ q195 :); have q218 := (fun
                                                                                                     (q137 : Tropic.Cmp q4 q29 q21 (Tropic.Op.inv q4 q19)) => have q201 := (fun (q139 : Tropic.Cmp q4 q29 q17 q10) =>
                                                                                                     have q197 := (Tropic.Mag.plus _ _ _ _ q196 _ (@Tropic.Mag.plus q4 _ q11 _ (@Tropic.Mag.weak q4 _ q11 q29 q21 _
                                                                                                     (@Tropic.spot_intro q4 _ 13 q21 19 rfl rfl) _ _ q187 q137 (@Tropic.Step.cmp_link q4 q29 q20 q21 (Tropic.Step.promo_cmp _ _ _ _ q136) q194)
                                                                                                     (Tropic.Mag.twoMark q4 q11)) _ (@Tropic.Mag.plus q4 _ q11 _ (@Tropic.Mag.weak q4 _ q11 q29 q12 _ q38 q19 _ q186
                                                                                                     (Classical.byContradiction q184) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.twoMark q4 q11)) _
                                                                                                     (@Tropic.Mag.weak q4 _ q11 q29 q17 _ q104 q10 _ q33 q139 q103 (Tropic.Mag.twoMark q4 q11)))) :); have q198 := (Tropic.Mag.plus _ _ _ _
                                                                                                     (Tropic.Mag.plus _ _ _ _ q190 _ q191) _ q197 :); have q199 := (Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q38 q37 q9 _ q198
                                                                                                     (@Tropic.checked q4 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q142 q199) :) :);
                                                                                                     have q202 := (Tropic.X.D.small q4 true q17 true q10 q80 (Tropic.X.NF.atom q4 q10) q201 :); have q212 := (fun
                                                                                                     (q138 : ¬Tropic.Promo q4 false q17 q18) => have q210 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q202 q86)
                                                                                                     (Tropic.X.D.lack q4 q17 false q18 q204 q207 q138) q209 :); have q211 := (Tropic.X.D.doneNeg _ _ _ _ _ q210
                                                                                                     (Tropic.X.NF.atom q4 q17) q205 :); (Tropic.Step.promo_sign _ _ _ _ q93 q211 :) :); have q213 := (Tropic.Step.promo_cmp _ _ _ _
                                                                                                     (Classical.byContradiction q212) :); have q214 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 _ q14 _
                                                                                                     (@Tropic.Mag.weak q4 _ q14 q29 q20 _ q105 q21 _ (@Tropic.spot_intro q4 _ 13 q21 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q136) q194
                                                                                                     (Tropic.Mag.twoMark q4 q14)) _ (@Tropic.Mag.weak q4 _ q14 q29 q21 _ (@Tropic.spot_intro q4 _ 13 q21 19 rfl rfl) _ _ q187 q137
                                                                                                     (@Tropic.Step.cmp_link q4 q29 q20 q21 (Tropic.Step.promo_cmp _ _ _ _ q136) q194) (Tropic.Mag.twoMark q4 q14))) _
                                                                                                     (@Tropic.Mag.plus q4 _ q14 _ (@Tropic.Mag.weak q4 _ q14 q29 q12 _ q38 q19 _ q186 (Classical.byContradiction q184)
                                                                                                     (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.twoMark q4 q14)) _ (@Tropic.Mag.weak q4 _ q14 q29 q17 _ q104 q18 _
                                                                                                     (@Tropic.spot_intro q4 _ 8 q18 19 rfl rfl) q213 q103 (Tropic.Mag.twoMark q4 q14))) :); have q215 := (Tropic.Mag.plus _ _ _ _
                                                                                                     (@Tropic.Mag.plus q4 _ q14 _ (@Tropic.Mag.ofUnit q4 _ q14 _ (Tropic.Mag.negUnit _ _ _ q188)) _ (@Tropic.Mag.plus q4 _ q14 _
                                                                                                     (@Tropic.Mag.ofUnit q4 _ q14 _ q106) _ (@Tropic.Mag.strong q4 _ q14 q10 q6 _ q32 q12 _ q38 q37 q9))) _ q214 :);
                                                                                                     have q216 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 8 q18 19 rfl rfl) _ _ q32 q60
                                                                                                     (Tropic.Step.cmp_link _ q29 _ _ q213 q103) _ q215 (@Tropic.checked q4 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _
                                                                                                     (Tropic.Mag.joinOut _ _ _ _ q55 q216) :) :); have q219 := (Tropic.X.D.small _ true _ true _ _ (@Tropic.X.NF.atom q4 _) q218 :);
                                                                                                     have q238 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q219 q220) q234 q237 :);
                                                                                                     have q239 := (Tropic.X.D.doneNeg _ _ _ _ _ q238 (Tropic.X.NF.atom q4 q21) q227 :); (Tropic.Step.promo_sign _ _ _ _ q136 q239 :) :);
                                                                                                     have q241 := (Tropic.X.D.lack q4 q20 true q21 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q226)
                                                                                                     (Tropic.X.NF.atom q4 q21) q240 :); have q278 := (fun (q135 : ¬Tropic.Cmp q4 q29 q20 (Tropic.Op.inv q4 q23)) =>
                                                                                                     have q267 := (Tropic.X.D.small _ true _ true _ _ (Tropic.X.NF.atom q4 (Tropic.Op.inv q4 q23)) q135 :);
                                                                                                     have q271 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q267 q268) q266 q270 :); have q274 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                                                     (Tropic.X.D.negate _ _ _ _ _ q241 q242) q271 q273 :); have q276 := (Tropic.X.D.doneNeg _ _ _ _ _ q274 (Tropic.X.NF.atom q4 q20) q275 :);
                                                                                                     have q277 := (Iff.mp (Tropic.Step.inv_good q4 q17 q20 rfl true true) q276 :); (Tropic.Step.promo_sign _ _ _ _ q93 q277 :) :);
                                                                                                     have q279 := (Tropic.Mag.weak _ _ _ _ _ _ q105 _ _ q131 (Classical.byContradiction q278) q194 (Tropic.Mag.twoMark q4 q13) :);
                                                                                                     have q280 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ q13 q29 q5 _ q47 q23 _ q130 (Classical.byContradiction q128)
                                                                                                     (Tropic.Step.cmp_z _ _ _ _ q46) (@Tropic.Mag.twoMark q4 q13)) _ q279 :); have q284 := (fun (q95 : Tropic.Cmp q4 q29 q17 q10) =>
                                                                                                     have q281 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 _ q13 _ (@Tropic.Mag.weak q4 _ q13 q29 q10 _ q33 _ _ q25
                                                                                                     (Tropic.Step.cost_lb q4 q10) (Tropic.Step.cmp_z _ _ _ _ q28) (@Tropic.Mag.twoMark q4 q13)) _
                                                                                                     (@Tropic.Mag.weak q4 _ q13 q29 q17 _ q104 q10 _ q33 q95 q103 (@Tropic.Mag.twoMark q4 q13))) _ q280 :);
                                                                                                     have q282 := (Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q47 q46 q9 _ (Tropic.Mag.plus _ _ _ _ q134 _ q281) (@Tropic.checked q4 _ _ 19 rfl
                                                                                                     (@Eq.refl Bool true)) :); have q283 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q100 q102) q282 :);
                                                                                                     (Tropic.Mag.finish _ _ q283 :) :); have q285 := (Tropic.X.D.small q4 true q17 true q10 q80 (Tropic.X.NF.atom q4 q10) q284 :);
                                                                                                     have q288 := (fun (q94 : ¬Tropic.Promo q4 false q17 q18) => have q286 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                                                     (Tropic.X.D.negate _ _ _ _ _ q285 q86) (Tropic.X.D.lack _ _ _ _ _ q207 q94) q209 :); have q287 := (Tropic.X.D.doneNeg _ _ _ _ _ q286
                                                                                                     (Tropic.X.NF.atom q4 q17) q205 :); (Tropic.Step.promo_sign _ _ _ _ q93 q287 :) :); have q289 := (Tropic.Step.promo_cmp _ _ _ _
                                                                                                     (Classical.byContradiction q288) :); have q290 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q4 _ q14 _ q6 _ q32 q10 _ q33 q28 q9) _
                                                                                                     (@Tropic.Mag.plus q4 _ q14 _ (@Tropic.Mag.strong q4 _ q14 q29 q10 _ q33 q17 _ q104 q284 (Tropic.Step.cmp_z _ _ _ _ q28)) _
                                                                                                     (@Tropic.Mag.weak q4 _ q14 q29 q17 _ q104 q18 _ (@Tropic.spot_intro q4 _ 8 q18 19 rfl rfl) q289 q103 (Tropic.Mag.twoMark q4 q14))) :);
                                                                                                     have q291 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 8 q18 19 rfl rfl) _ _ q32 q60
                                                                                                     (Tropic.Step.cmp_link _ q29 _ _ q289 q103) _ q290 (@Tropic.checked q4 _ _ 19 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
                                                                                                     (Tropic.Mag.joinOut _ _ _ _ q55 q291) :) :); have q294 := (Tropic.X.D.lack q4 q10 true q17 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4)
                                                                                                     (⟨1, 0, 0⟩) q203) (Tropic.X.NF.atom q4 q17) q293 :); have q303 := (fun (q61 : ¬Tropic.Promo q4 true q10 q18) =>
                                                                                                     have q297 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q207 q61) q296 :); have q300 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                                                     (Tropic.X.D.negate _ _ _ _ _ q294 q295) q297 q299 :); have q301 := (Tropic.X.D.doneNeg _ _ _ _ _ q300 (Tropic.X.NF.atom q4 q10) q71 :);
                                                                                                     (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q92) q301 :) :); have q304 := (Tropic.Step.promo_cmp _ _ _ _
                                                                                                     (Classical.byContradiction q303) :); have q305 := (Tropic.Step.cmp_link _ q29 _ _ q304 (Tropic.Step.cmp_z _ _ _ _ q28) :);
                                                                                                     have q306 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 8 q18 19 rfl rfl) _ _ q32 q60 q305 _ (@Tropic.Mag.plus q4 _ q14 _
                                                                                                     (@Tropic.Mag.strong q4 _ q14 _ q6 _ q32 q10 _ q33 q28 q9) _ (@Tropic.Mag.weak q4 _ q14 q29 q10 _ q33 q18 _
                                                                                                     (@Tropic.spot_intro q4 _ 8 q18 19 rfl rfl) q304 (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.twoMark q4 q14)))
                                                                                                     (@Tropic.checked q4 _ _ 19 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q55 q306) :)
                                                                                                   exact Classical.byContradiction q308),
    by (set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q3 := -tier z 11 / 2
        have q4 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 11) 50 rfl)
        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
        let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
        let q7 := Ej 11
        let q8 := Tropic.Step.one q6
        have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Ej 50) q8) (@Iff.refl _) q4
        let q10 := Scale.v z.G
        have q11 := Tropic.Step.cmp_link q6 q10 (Ej 50) q8 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9)
        let q12 := Ej 9
        have q13 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Ej 0) q12) q7) q10)
        have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)
        let q15 := q7 - Scale.R.val (Scale.res z.G q7)
        let q16 := Q 510000000
        let q17 := Tropic.Step.cost q6 q16
        let q18 := Scale.R.val (Scale.res z.G q12)
        let q19 := Tropic.Op.inv q6 q18
        let q20 := Scale.R.val (sales d x)
        let q21 := q12 - q18
        let q22 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (-tier z 11)) (@Scale.R.val z.G 2)
        let q23 := Tropic.Op.sub q6 q20 q22
        have q24 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q12) fun h => Tropic.Step.cost q6 q12)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                              (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 50) fun h => q15))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q17) (Tropic.fork q6 8 (fun h => q16) fun h =>
          q18)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q19) fun h => q20) (Tropic.fork q6 12 (fun h => q21) fun h => q23))) }) 2 (Tropic.Step.cost q6 q12) 17 rfl rfl
        have q25 := Tropic.Mag.marked _ _ _ _ _ q24 (Tropic.Mag.rightMark _ _ _ _ q14)
        have q26 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 9 rfl)
        have q27 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) q12 q8) (@Iff.refl _) q26
        let q28 := Tropic.Step.two q6
        have q29 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q12) fun h => Tropic.Step.cost q6 q12)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                              (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 50) fun h => q15))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q17) (Tropic.fork q6 8 (fun h => q16) fun h =>
          q18)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q19) fun h => q20) (Tropic.fork q6 12 (fun h => q21) fun h => q23))) }) 1 q12 17 rfl rfl
        have q30 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Ej 0) q12) q7) q10)
        have q31 := Tropic.Mag.weak _ _ _ q28 _ _ q29 _ _ q24 (Tropic.Step.cost_lb q6 q12) (Tropic.Step.cmp_z _ _ _ _ q27) q30
        have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q8 17 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q25 _ q31)
        have q33 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q12) fun h => Tropic.Step.cost q6 q12)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                              (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 50) fun h => q15))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q17) (Tropic.fork q6 8 (fun h => q16) fun h =>
          q18)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q19) fun h => q20) (Tropic.fork q6 12 (fun h => q21) fun h => q23))) }) 0 q8 17 rfl rfl
        have q34 := Tropic.checked q6 ({ base := 17, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q12) fun h => Tropic.Step.cost q6 q12)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                           q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 50) fun h => q15))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q17) (Tropic.fork q6 8 (fun h => q16) fun h => q18))
          (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q19) fun h => q20) (Tropic.fork q6 12 (fun h => q21) fun h => q23))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 17 1))))))) 17 rfl rfl
        have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q29 q27 q11 _ q32 q34
        have q36 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 9) 11 rfl)
        have q37 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q7 q8) (@Iff.refl _) q36
        have q38 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q12) fun h => Tropic.Step.cost q6 q12)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                              (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 50) fun h => q15))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q17) (Tropic.fork q6 8 (fun h => q16) fun h =>
          q18)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q19) fun h => q20) (Tropic.fork q6 12 (fun h => q21) fun h => q23))) }) 3 q7 17 rfl rfl
        have q39 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q12) fun h => Tropic.Step.cost q6 q12)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                              (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 50) fun h => q15))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q17) (Tropic.fork q6 8 (fun h => q16) fun h =>
          q18)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q19) fun h => q20) (Tropic.fork q6 12 (fun h => q21) fun h => q23))) }) 4 (Tropic.Step.cost q6 q7) 17 rfl rfl
        have q40 := Tropic.Mag.weak _ _ _ q28 _ _ q38 _ _ q39 (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q37) q30
        have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q7 _ (@Tropic.spot_intro q6 _ 4 _ 17 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q7 (Tropic.Mag.leftMark _ _ _ _ q13))) _ q40
        have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q33)) _ q41
        have q43 := Tropic.checked q6 ({ base := 17, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q12) fun h => Tropic.Step.cost q6 q12)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                           q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 50) fun h => q15))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q17) (Tropic.fork q6 8 (fun h => q16) fun h => q18))
          (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q19) fun h => q20) (Tropic.fork q6 12 (fun h => q21) fun h => q23))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 17 3))))))) 17 rfl rfl
        have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q38 q37 q11 _ q42 q43
        have q45 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q35 q44) (@Tropic.Mag.forceOut q6 _ _ q7 q8 _ q33 _ _ (@Tropic.spot_intro q6 _ 5 _ 17 rfl rfl) q9 q11 _ (@Tropic.Mag.weak q6 _ _ q10 _ _
          (@Tropic.spot_intro q6 _ 5 _ 17 rfl rfl) q8 _ q33 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q6 _ _ q10 q13)) (@Tropic.checked q6 _ _ 17 rfl rfl))
        have q48 := fun (q46 : ¬Tropic.Cmp q6 q10 q7 q8) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q6 _ _ q10 q45 (@Tropic.Mag.forceOut q6 _ _ q10 q8 _ q33 q7 _ q38 q46 q11 _ q42 q43))
        have q49 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q7) (Classical.byContradiction q48)
        have q50 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q8 q15) (@Iff.refl _) q49
        have q53 := Tropic.Op.flipMul q6 (-Scale.R.val (tier z 11)) (Tropic.Op.inv q6 2) q22 (Tropic.Op.divRow q6 (-Scale.R.val (tier z 11)) 2)
        have q54 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
        let q55 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (Scale.res z.G q7)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
        let q56 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q55
        have q57 := Tropic.Op.negRow q6 (Scale.R.val (Scale.res z.G q7))
        have q58 := Tropic.X.NF.atom q6 (Scale.R.val (Scale.res z.G q7))
        have q59 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q60 := Tropic.X.NF.sub _ (Tropic.Step.zero q6) _ (-Scale.R.val (tier z 11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) _ _ q57 rfl q58 q59
        have q61 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q55
        have q62 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q61 rfl
        have q63 := Tropic.X.NF.scale q6 (-Scale.R.val (tier z 11)) q22 q56 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 1⟩) q55) 1 1 0 1 (@Eq.refl Bool true) (Tropic.Op.scaleMul _ _ _ _ _ _ q53 q54) q60 q62
        have q64 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q55 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
        let q65 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
        have q66 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q65)
        have q67 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q64 q66
        have q68 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q20 q22) (Tropic.X.NF.atom q6 q20) q63 q67
        have q73 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q61 rfl
        have q74 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q65
        have q75 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q74 rfl
        have q76 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q55) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) q65)
        have q77 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q73 q75 q76
        have q83 := fun (q81 : ¬Tropic.Cmp q6 q10 q12 q8) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q6 _ _ q10 q45 (@Tropic.Mag.forceOut q6 _ _ q10 q8 _ q33 q12 _ q29 q81 q11 _ q32 q34))
        have q84 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q12) (Classical.byContradiction q83)
        have q85 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q8 q21) (@Iff.refl _) q84
        have q88 := fun (q86 : Tropic.Good q6 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q16) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q16 true q86)
        have q90 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Ej 0) q12) q7) q10) _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q33))
        have q91 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q12) fun h => Tropic.Step.cost q6 q12)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                              (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 50) fun h => q15))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q17) (Tropic.fork q6 8 (fun h => q16) fun h =>
          q18)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q19) fun h => q20) (Tropic.fork q6 12 (fun h => q21) fun h => q23))) }) 7 q17 17 rfl rfl
        have q92 := Tropic.Mag.scaleLB _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Ej 0) q12) q7) q10) _ _ q91
        have q96 := fun (q94 : Tropic.Good q6 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q94)
        have q99 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q12) fun h => Tropic.Step.cost q6 q12)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                              (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 50) fun h => q15))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q17) (Tropic.fork q6 8 (fun h => q16) fun h =>
          q18)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q19) fun h => q20) (Tropic.fork q6 12 (fun h => q21) fun h => q23))) }) 8 q16 17 rfl rfl
        have q100 := @Iff.mp _ (¬Tropic.Cmp q6 q28 q16 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
        have q101 := Tropic.checked q6 ({ base := 17, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q12) fun h => Tropic.Step.cost q6 q12)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                            (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 50) fun h => q15))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q17) (Tropic.fork q6 8 (fun h => q16) fun h => q18))
          (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q19) fun h => q20) (Tropic.fork q6 12 (fun h => q21) fun h => q23))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 17 7)))))) 17 rfl rfl
        have q103 := fun (q93 : Tropic.Cmp q6 q28 q17 q8) => have q97 := (Tropic.Mag.weak _ _ _ _ _ _ q91 _ _ q33 q93 q96 (Tropic.Mag.rootMark q6 q28) :); have q98 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q28 q28 q16 _
          (@Tropic.spot_intro q6 _ 8 q16 17 rfl rfl) q17 _ q91 (@Tropic.Step.cost_lb q6 q16) q88 (@Tropic.Mag.rootMark q6 q28)) _ q97 :); have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q99 q100 q11 _ q98 q101 :);
          (Tropic.Mag.finish _ _ q102 :)
        have q104 := Tropic.Mag.weak _ _ _ q28 _ _ q91 _ _ (@Tropic.spot_intro q6 _ 8 q16 17 rfl rfl) (Tropic.Step.cost_ub _ _ q103) q96 q30
        have q109 := fun (q80 : Tropic.Promo q6 true q16 q21) => have q89 := (Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q80) q88 :); have q105 := (Tropic.Mag.plus _ _ _ _ q104 _
          (@Tropic.Mag.weak q6 _ _ q28 q16 _ q99 q21 _ (@Tropic.spot_intro q6 _ 12 q21 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q80) q88 q30) :); have q106 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q90 _ q92) _ q105 :);
          have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 12 q21 17 rfl rfl) _ _ q33 q85 q89 _ q106 (@Tropic.checked q6 _ _ 17 rfl (@Eq.refl Bool true)) :);
          (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q45 q107) :)
        have q110 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q111 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
        have q112 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q110 q111
        have q113 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q12 q18) (Tropic.X.NF.atom q6 q12) (Tropic.X.NF.atom q6 q18) q112
        have q114 := Tropic.X.D.lack q6 q16 true q21 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps
          (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) q113 q109
        have q115 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q116 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
        have q117 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q115 q110 q116
        have q119 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q120 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
        have q121 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q110 q120
        have q123 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 (Ej 0) q16)) (Tropic.Op.eqSub q6 (Ej 0) q16) (And.left (And.right (Ej_trigger 0)))
        have q124 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q125 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
          (Tropic.X.NF.setup q6))))
        have q126 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q124 q125
        have q127 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (Ej 0) q16) (Tropic.X.NF.atom q6 (Ej 0)) (Tropic.X.NF.atom q6 q16) q126
        have q128 := Tropic.X.D.good _ _ q16 _ _ _ q127 (Tropic.Step.of_zero _ _ false q123)
        have q129 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q130 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q129 q125
        have q131 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (Ej 0) q12) (Tropic.X.NF.atom q6 (Ej 0)) (Tropic.X.NF.atom q6 q12) q130
        have q132 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Ej 0) q12)) (Tropic.Op.leSub q6 (Ej 0) q12) (@And.left _ _ (@Ej_trigger _))
        have q133 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q134 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q133 q129 q116
        have q135 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q131 q132) q134
        have q136 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
          (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
        have q137 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q16 (nat_lit 1)
          (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
        have q138 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q133 q136 q137
        have q139 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
        have q140 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q129 q139
        have q144 := fun (q79 : ¬Tropic.Promo q6 true q16 q18) => have q118 := (Tropic.X.D.lack q6 q16 true q18 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1)
          (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.X.NF.atom q6 q18) q79 :); have q122 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q118 q119) (Tropic.X.D.negate _ _ _ _ _ q114 q117) q121 :);
          have q141 := (Tropic.X.D.plus _ _ _ _ _ _ q122 (Tropic.X.D.plus _ _ _ _ _ _ q128 q135 q138) q140 :); have q142 := (Tropic.X.D.doneNeg _ _ _ _ _ q141 (Tropic.X.NF.atom q6 q16) q124 :);
          (@Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q16) (@And.left _ _ (@Q_large _)) q142 :)
        have q145 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q144)
        have q146 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q12) fun h => Tropic.Step.cost q6 q12)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                               (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 50) fun h => q15))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q17) (Tropic.fork q6 8 (fun h => q16) fun h =>
          q18)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q19) fun h => q20) (Tropic.fork q6 12 (fun h => q21) fun h => q23))) }) 9 q18 17 rfl rfl
        have q147 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q12) fun h => Tropic.Step.cost q6 q12)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                               (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 50) fun h => q15))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q17) (Tropic.fork q6 8 (fun h => q16) fun h =>
          q18)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q19) fun h => q20) (Tropic.fork q6 12 (fun h => q21) fun h => q23))) }) 10 q19 17 rfl rfl
        have q148 := Tropic.Mag.ofInv _ _ _ _ q146 _ _ q147 (@Eq.refl (Hy ℝ) q19) (Tropic.Step.cmp_link _ q28 _ _ q145 q88)
        have q149 := Tropic.Mag.ofUnit _ _ q28 _ (Tropic.Mag.negUnit _ _ _ q148)
        have q150 := Tropic.Mag.plus _ _ _ _ q149 _ (@Tropic.Mag.plus q6 _ q28 _ (@Tropic.Mag.scaleLB q6 _ q28 q16 _ q91) _ (@Tropic.Mag.times q6 _ q28 _ (@Tropic.Mag.weak q6 _ q28 q28 q17 _ q91 q16 _ q99 (Tropic.Step.cost_ub _ _ q103) q96
          (Tropic.Mag.rootMark q6 q28)) 2))
        have q156 := Tropic.checked q6 ({ base := 17, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q12) fun h => Tropic.Step.cost q6 q12)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                            (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 5 (fun h => Ej 50) fun h => q15))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q17) (Tropic.fork q6 8 (fun h => q16) fun h => q18))
          (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q19) fun h => q20) (Tropic.fork q6 12 (fun h => q21) fun h => q23))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 17 8))))))) 17 rfl rfl
        have q160 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q161 := Tropic.Op.subRow q6 (q20 + Scale.R.val (tier z 11)) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 9)))
        have q162 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q65) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q55)
        have q163 := Tropic.X.NF.add q6 q20 (Scale.R.val (Scale.res z.G q7)) (q20 + Scale.R.val (tier z 11)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q65) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q55)
          (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q55) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q65)) (@Eq.refl (Hy ℝ) (q20 + Scale.R.val (tier z 11)))
          (Tropic.X.NF.atom q6 q20) q58 q162
        have q164 := Tropic.Op.scaleMul _ _ _ (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 9))) _ _ (Tropic.Op.divRow q6 q8 q18) (Tropic.Op.oneRow q6)
        have q165 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
        have q166 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q165 (@Eq.refl Bool true)
        have q167 := Tropic.X.NF.scale q6 q19 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 9))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩)
          (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q19
          (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) 0 1 0 0 (@Eq.refl Bool true) q164 (Tropic.X.NF.atom q6 q19) q166
        have q168 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q169 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q55)
        have q170 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q168 q169
        have q171 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q55) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q65)
        have q172 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q170 q171
        have q173 := Tropic.X.NF.sub _ _ _ _ _ _ _ q161 q163 q167 q172
        have q174 := @Iff.mp (Scale.R.val (sales d x + tier z 11) ≤ Scale.R.val (1 / tier z 9)) (@Tropic.Good q6 true true (@Tropic.Op.sub q6 (q20 + Scale.R.val (tier z 11)) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
          (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 9))))) (@Tropic.Op.leSub q6 _ _) (@Iff.mp _ _ (@RTrop.le _ _ _) f)
        have q175 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q176 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q177 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q176 q168 q116
        have q178 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q177 q175 q116
        have q179 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q20 _ _ _ q173 q174) q178
        have q180 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q56
        have q181 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q168 q180
        have q182 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q56 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q65)
        have q183 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q181 q182
        have q185 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q65 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q186 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q176 q185 q66
        let q209 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q56 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
          (Tropic.X.NF.setup q6))))
        have q210 := Tropic.Op.subRow q6 q7 (Scale.R.val (Scale.res z.G q7))
        have q211 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
        have q212 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q59 q211
        have q213 := Tropic.X.NF.sub _ _ _ _ _ _ _ q210 (Tropic.X.NF.atom q6 q7) q58 q212
        have q214 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q215 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q59 q214 q116
        have q217 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
        have q218 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q59 q217
        have q219 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q65) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
          (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
        have q220 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
          (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
          (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q65))
        have q221 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q218 q219 q220
        have q222 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1)
          (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q65))
        have q223 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q168 q222
        have q227 := fun (q225 : ¬Tropic.Good q6 true false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q16) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q225)
        have q228 := Tropic.X.D.good q6 true q20 false q16 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
          (Tropic.X.NF.atom q6 q16) (Classical.byContradiction q227)
        have q229 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q230 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q229 q125
        have q231 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (Ej 0) q7) (Tropic.X.NF.atom q6 (Ej 0)) (Tropic.X.NF.atom q6 q7) q230
        have q232 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Ej 0) q7)) (Tropic.Op.leSub q6 (Ej 0) q7) (@And.left _ _ (@Ej_trigger _))
        have q233 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q133 q229 q116
        have q234 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q20 _ _ _ q231 q232) q233
        have q235 := Tropic.X.D.good _ _ q20 _ _ _ q127 (Tropic.Step.of_zero _ _ false q123)
        have q236 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
          (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
        have q237 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q16 (nat_lit 1)
          (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
        have q238 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q133 q236 q237
        have q239 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q240 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q239 q211
        have q241 := Tropic.X.D.plus _ _ _ _ _ _ q228 (Tropic.X.D.plus _ _ _ _ _ _ q235 q234 q238) q240
        have q242 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q65)
        have q243 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q229 q242
        have q244 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q254 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q74 rfl
        have q255 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q61 rfl
        have q256 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q165 rfl
        have q257 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 1⟩) q55) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 1⟩) (@Cash.Proof.pre (Hy ℝ)
          (Tropic.X.NF.setup q6) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
        have q258 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q255 q256 q257
        have q259 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 1⟩) q55) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 1⟩)
          (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 1⟩) q65)
        have q260 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q258 q254 q259
        have q261 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q173 q174) q260
        have q263 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q165 rfl
        have q264 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
        have q265 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 1⟩) q55)
        have q266 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q264 q265
        have q267 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 1⟩) q55) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 1⟩) q65)
        have q268 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q266 q267
        have q270 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q65 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
        have q271 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 1⟩) q55) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q65)
        have q272 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q270 q271
        have q274 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q55 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
        have q275 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q274 q244 q116
        have q286 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) q61 rfl
        have q287 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q74 rfl
        have q288 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q56 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 2, 0⟩) q65)
        have q289 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q286 q287 q288
        have q291 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q65 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
        have q292 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q291 q180
        have q295 := Tropic.X.D.plus _ _ _ _ _ _ q128 (@Tropic.X.D.negate q6 _ q16 _ _ (@Tropic.X.D.good q6 _ q16 _ _ _ q231 q232) q233) q238
        have q296 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q229 q139
        have q297 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q55) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
          (Tropic.X.NF.setup q6) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
        have q298 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q296 q297
        have q299 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
        have q300 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q59 q299
        have q309 := fun (q1 : ¬sales d x ≤ q3) => have q71 := (fun (q69 : ¬Tropic.Good q6 true false q23) => q1 (@Iff.mpr _ _ (@RTrop.le _ _ q3) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q20 q22) (@Tropic.Step.sign_cover q6 q23 q69))) :);
          have q72 := (Tropic.X.D.good _ _ q20 _ _ _ q68 (Classical.byContradiction q71) :); have q189 := (fun (q52 : Tropic.Promo q6 false q16 q20) => have q158 := (fun (q78 : Tropic.Cmp q6 q28 q20 q19) =>
          have q151 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q28 q28 q16 _ q99 q18 _ q146 q145 q88 (Tropic.Mag.rootMark q6 q28)) _ (@Tropic.Mag.weak q6 _ q28 q28 q20 _ (@Tropic.spot_intro q6 _ 11 q20 17 rfl rfl) q19 _ q147 q78
          (@Tropic.Step.cmp_link q6 q28 q16 q20 (@Tropic.Step.promo_cmp q6 q16 q20 _ q52) q88) (Tropic.Mag.rootMark q6 q28)) :); have q152 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q28 q28 q16 _ q99 q20 _
          (@Tropic.spot_intro q6 _ 11 q20 17 rfl rfl) (@Tropic.Step.promo_cmp q6 q16 q20 _ q52) q88 (Tropic.Mag.rootMark q6 q28)) _ q151 :); have q153 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 7 q17 17 rfl rfl) _
          (Tropic.Mag.plus _ _ _ _ q150 _ q152) (@Tropic.checked q6 _ _ 17 rfl (@Eq.refl Bool true)) :); have q154 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q91 q153) _ (@Tropic.Mag.weak q6 _ q28 q28 q16 _ q99 q17 _ q91
          (@Tropic.Step.cost_lb q6 q16) q88 (Tropic.Mag.rootMark q6 q28)) :); have q155 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q28 _ (@Tropic.Mag.ofOne q6 _ _ q33)) _ q154 :);
          have q157 := (Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q99 q100 q11 _ q155 q156 :); (Tropic.Mag.finish _ _ q157 :) :); have q159 := (Tropic.X.D.small _ true _ true _ _ (Tropic.X.NF.atom q6 q19) q158 :);
          have q184 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q159 q160) q179 q183 :); have q187 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q72 q77) q184 q186 :);
          have q188 := (Tropic.X.D.donePos _ _ _ _ q187 (Tropic.X.NF.atom q6 q20) :); (Tropic.Step.promo_sign _ _ _ _ q52 q188 :) :); have q190 := (Tropic.X.D.lack q6 q16 false q20 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
          (⟨1, 0, 0⟩) q65) (Tropic.X.NF.atom q6 q20) q189 :); have q198 := (fun (q196 : Tropic.Good q6 false false q23) => have q197 := (@Iff.mpr (q20 ≤ Scale.R.val q3) (Tropic.Good q6 true true q23) (Tropic.Op.leSub q6 q20 q22)
          (Tropic.Step.of_zero _ _ true q196) :); (q1 (Iff.mpr (@RTrop.le z.G (sales d x) q3) q197) :) :); have q285 := (fun (q191 : Tropic.Cmp q6 q28 q16 q23) => have q252 := (fun (q193 : Tropic.Promo q6 true q23 q20) =>
          have q199 := (Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q193) q198 :); have q207 := (fun (q195 : Tropic.Cmp q6 q28 q20 q19) => have q200 := (Tropic.Mag.weak _ _ _ _ _ _
          (@Tropic.spot_intro q6 _ 11 q20 17 rfl rfl) _ _ q147 q195 q199 (Tropic.Mag.rootMark q6 q28) :); have q201 := (Tropic.Mag.plus _ _ _ _ q200 _ (@Tropic.Mag.weak q6 _ q28 q28 q23 _ (@Tropic.spot_intro q6 _ 13 q23 17 rfl rfl) q20 _
          (@Tropic.spot_intro q6 _ 11 q20 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q193) q198 (Tropic.Mag.rootMark q6 q28)) :); have q202 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 _ q28 _
          (@Tropic.Mag.weak q6 _ q28 q28 q16 _ q99 q23 _ (@Tropic.spot_intro q6 _ 13 q23 17 rfl rfl) q191 q88 (Tropic.Mag.rootMark q6 q28)) _ (@Tropic.Mag.weak q6 _ q28 q28 q16 _ q99 q18 _ q146 q145 q88
          (Tropic.Mag.rootMark q6 q28))) _ q201 :); have q203 := (Tropic.Mag.forceMark _ _ _ _ _ q91 _ (Tropic.Mag.plus _ _ _ _ q150 _ q202) (@Tropic.checked q6 _ _ 17 rfl (@Eq.refl Bool true)) :); have q204 := (Tropic.Mag.plus _ _ _ _
          (Tropic.Mag.marked _ _ _ _ _ q91 q203) _ (@Tropic.Mag.weak q6 _ q28 q28 q16 _ q99 q17 _ q91 (@Tropic.Step.cost_lb q6 q16) q88 (Tropic.Mag.rootMark q6 q28)) :); have q205 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q28 _
          (@Tropic.Mag.ofOne q6 _ _ q33)) _ q204 :); have q206 := (Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q99 q100 q11 _ q205 q156 :); (Tropic.Mag.finish _ _ q206 :) :); have q208 := (Tropic.X.D.small _ true _ true _ _
          (Tropic.X.NF.atom q6 q19) q207 :); have q246 := (fun (q194 : ¬Tropic.Promo q6 true q20 q15) => have q216 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q6 q20 true q15 q209 q213 q194) q215 :);
          have q224 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q208 q160) (Tropic.X.D.plus _ _ _ _ _ _ q179 q216 q221) q223 :); have q245 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q224 q241 q243)
          (Tropic.X.NF.atom q6 q20) q244 :); (Tropic.Step.promo_sign _ _ _ _ q193 q245 :) :); have q247 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q246) :); have q248 := (Tropic.Mag.plus _ _ _ _
          (@Tropic.Mag.weak q6 _ _ q28 q16 _ q99 q23 _ (@Tropic.spot_intro q6 _ 13 q23 17 rfl rfl) q191 q88 q30) _ (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.weak q6 _ _ q28 q23 _ (@Tropic.spot_intro q6 _ 13 q23 17 rfl rfl) q20 _
          (@Tropic.spot_intro q6 _ 11 q20 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q193) q198 q30) _ (@Tropic.Mag.weak q6 _ _ q28 q20 _ (@Tropic.spot_intro q6 _ 11 q20 17 rfl rfl) q15 _
          (@Tropic.spot_intro q6 _ 6 q15 17 rfl rfl) q247 q199 q30)) :); have q249 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 _ _ _ q90 _ (@Tropic.Mag.plus q6 _ _ _ q92 _ q104)) _ q248 :); have q250 := (Tropic.Mag.forceOut _ _ _ _ _ _
          (@Tropic.spot_intro q6 _ 6 q15 17 rfl rfl) _ _ q33 q50 (Tropic.Step.cmp_link _ q28 _ _ q247 q199) _ q249 (@Tropic.checked q6 _ _ 17 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q45 q250) :) :);
          have q253 := (Tropic.X.D.lack q6 q23 true q20 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q65) (Tropic.X.NF.atom q6 q20) q252 :); have q277 := (fun (q192 : ¬Tropic.Cmp q6 q28 q23 q19) =>
          have q262 := (Tropic.X.D.small _ true _ true _ _ (Tropic.X.NF.atom q6 q19) q192 :); have q269 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q262 q263) q261 q268 :); have q273 := (Tropic.X.D.plus _ _ _ _ _ _
          (Tropic.X.D.scale _ _ _ _ _ _ _ _ q253 q254) q269 q272 :); have q276 := (@Iff.mpr (q20 ≤ Scale.R.val q3) (Tropic.Good q6 true true q23) (Tropic.Op.leSub q6 q20 q22) (Tropic.X.D.doneNeg _ _ _ _ _ q273 q68 q275) :); (q1 (Iff.mpr
          (@RTrop.le z.G (sales d x) q3) q276) :) :); have q278 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 13 q23 17 rfl rfl) _ _ q147 (Classical.byContradiction q277) q198 (Tropic.Mag.rootMark q6 q28) :);
          have q279 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q28 q28 q16 _ q99 q18 _ q146 q145 q88 (Tropic.Mag.rootMark q6 q28)) _ q278 :); have q280 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q28 q28 q16 _ q99 q23 _
          (@Tropic.spot_intro q6 _ 13 q23 17 rfl rfl) q191 q88 (Tropic.Mag.rootMark q6 q28)) _ q279 :); have q281 := (Tropic.Mag.forceMark _ _ _ _ _ q91 _ (Tropic.Mag.plus _ _ _ _ q150 _ q280) (@Tropic.checked q6 _ _ 17 rfl
          (@Eq.refl Bool true)) :); have q282 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q91 q281) _ (@Tropic.Mag.weak q6 _ q28 q28 q16 _ q99 q17 _ q91 (@Tropic.Step.cost_lb q6 q16) q88 (Tropic.Mag.rootMark q6 q28)) :);
          have q283 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q28 _ (@Tropic.Mag.ofOne q6 _ _ q33)) _ q282 :); have q284 := (Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q99 q100 q11 _ q283 q156 :); (Tropic.Mag.finish _ _ q284 :) :);
          have q290 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q68 q285) q289 :); have q293 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q190 q75) q290 q292 :); have q304 := (fun
          (q51 : ¬Tropic.Promo q6 true q16 q15) => have q294 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q213 q51) q215 :); have q301 := (Tropic.X.D.plus _ _ _ _ _ _ q293 (Tropic.X.D.plus _ _ _ _ _ _ q294 q295 q298) q300 :);
          have q302 := (Tropic.X.D.doneNeg _ _ _ _ _ q301 (Tropic.X.NF.atom q6 q16) q124 :); (@Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q16) (@And.left _ _ (@Q_large _)) q302 :) :);
          have q305 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q304) :); have q306 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q90 _ q92) _ (@Tropic.Mag.plus q6 _ _ _ q104 _
          (@Tropic.Mag.weak q6 _ _ q28 q16 _ q99 q15 _ (@Tropic.spot_intro q6 _ 6 q15 17 rfl rfl) q305 q88 q30)) :); have q307 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 6 q15 17 rfl rfl) _ _ q33 q50
          (Tropic.Step.cmp_link _ q28 _ _ q305 q88) _ q306 (@Tropic.checked q6 _ _ 17 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q45 q307) :)
        exact Classical.byContradiction q309),fun j => by (set_option backward.isDefEq.respectTransparency false in
                                                           rename_i qi1 qi2
                                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                           let q3 := tier z 7
                                                           have q4 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 9) 50 rfl)
                                                           have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                           let q7 := Ej 9
                                                           let q8 := Tropic.Step.one q6
                                                           have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Ej 50) q8) (@Iff.refl _) q4
                                                           let q10 := Scale.v z.G
                                                           have q11 := Tropic.Step.cmp_link q6 q10 (Ej 50) q8 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                           let q12 := Ej 0
                                                           let q13 := Ej 7
                                                           let q14 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q12 q13) q7) q10
                                                           have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q14)
                                                           have q16 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                                                           let q17 := Scale.R.val (Scale.res z.G q7)
                                                           let q18 := q7 - q17
                                                           let q19 := Q 510000000
                                                           let q20 := Tropic.Step.cost q6 q19
                                                           let q21 := Tropic.Op.inv q6 q17
                                                           let q22 := Scale.R.val (Scale.res z.G q13)
                                                           let q23 := q13 - q22
                                                           let q24 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q13) fun h =>
                                                                                              Tropic.Step.cost q6 q13)) (Tropic.fork q6 3 (fun h => q7) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q7) fun h => Ej 50))) (Tropic.fork q6 8
                                                             (Tropic.fork q6 6 (fun h => q18) (Tropic.fork q6 7 (fun h => q20) fun h => q19)) (Tropic.fork q6 9 (fun h => q17) (Tropic.fork q6 10 (fun h => q21) fun h => q23))) }
                                                           have q25 := Tropic.spot_intro q6 q24 2 (Tropic.Step.cost q6 q13) 13 rfl rfl
                                                           have q26 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 7 rfl)
                                                           have q27 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q13 q8) (@Iff.refl _) q26
                                                           let q28 := Tropic.Step.two q6
                                                           have q29 := Tropic.Mag.weak q6 q24 q14 q28 q13 (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q6 q24 1 q13 13 rfl rfl) (Tropic.Step.cost q6 q13) (Tropic.Pack.spot
                                                             (Nat.pow 13 2)) q25 (Tropic.Step.cost_lb q6 q13) (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.twoMark q6 q14)
                                                           have q30 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q25 q16) _ q29
                                                           have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q8 13 rfl rfl))) _ q30
                                                           have q32 := Tropic.checked q6 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 13 1))))))) 13 rfl rfl
                                                           have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q24 1 q13 13 rfl rfl) q27 q11 _ q31 q32
                                                           have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl)
                                                           have q35 := Tropic.spot_intro q6 q24 4 (Tropic.Step.cost q6 q7) 13 rfl rfl
                                                           have q36 := Tropic.Mag.marked _ _ _ _ _ q35 (@Tropic.Mag.rightMark q6 q14 _ q7 q15)
                                                           have q37 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 7) 9 rfl)
                                                           have q38 := @Iff.mp _ (¬Tropic.Cmp q6 q13 q7 q8) (@Iff.refl _) q37
                                                           have q39 := Tropic.Mag.weak q6 q24 q14 q28 q7 (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q6 q24 3 q7 13 rfl rfl) (Tropic.Step.cost q6 q7) (Tropic.Pack.spot
                                                             (Nat.pow 13 4)) q35 (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.twoMark q6 q14)
                                                           have q40 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q34) _ (Tropic.Mag.plus _ _ _ _ q36 _ q39)
                                                           have q41 := Tropic.checked q6 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 13 3))))))) 13 rfl rfl
                                                           have q42 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q24 3 q7 13 rfl rfl) q38 q11 _ q40 q41
                                                           have q43 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q42) (@Tropic.Mag.forceOut q6 q24 q14 q7 q8 _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) _ _
                                                             (@Tropic.spot_intro q6 q24 5 _ 13 rfl rfl) q9 q11 _ (@Tropic.Mag.weak q6 q24 q14 q10 _ _ (@Tropic.spot_intro q6 q24 5 _ 13 rfl rfl) q8 _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl)
                                                             (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q6 q14 _ q10 (Tropic.Mag.rootMark q6 q14))) (@Tropic.checked q6 q24 _ 13 rfl rfl))
                                                           have q46 := fun (q44 : ¬Tropic.Cmp q6 q10 q7 q8) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q6 q14 _ q10 q43 (@Tropic.Mag.forceOut q6 q24 q14 q10 q8 _
                                                             (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) q7 _ (Tropic.spot_intro q6 q24 3 q7 13 rfl rfl) q44 q11 _ q40 q41))
                                                           have q47 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q7) (Classical.byContradiction q46)
                                                           have q48 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q8 q18) (@Iff.refl _) q47
                                                           let q53 := |Scale.R.val (Slip.pay x j)|
                                                           let q54 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) (Scale.R.val q3)
                                                           have q55 := Tropic.Op.scaleMul q6 2 q22 q54 1 2 rfl (Tropic.Op.castRow q6 2)
                                                           let q56 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                           have q57 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q56
                                                           have q58 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q57 (@Eq.refl Bool true)
                                                           let q59 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q56
                                                           have q60 := Tropic.X.NF.scale q6 q22 q54 q59 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) q56) 0 2 1 0 (@Eq.refl Bool true) q55 (Tropic.X.NF.atom q6 q22) q58
                                                           have q61 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q56 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                           let q62 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q53 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                           let q63 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q62
                                                           have q64 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q63
                                                           have q65 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q61 q64
                                                           have q66 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q53 q54) (Tropic.X.NF.atom q6 q53) q60 q65
                                                           let q71 := Scale.R.val |Slip.pay x j| - Scale.R.val q3
                                                           let q72 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 9))
                                                           have q73 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           let q74 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q56
                                                           have q75 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q6) q63 q74 q59 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q63 q73 q64
                                                           have q76 := Tropic.X.NF.sub q6 q53 q22 q71 q63 q59 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q63 q74) (Tropic.Op.subRow q6 q53 q22) (Tropic.X.NF.atom q6 q53)
                                                             (Tropic.X.NF.atom q6 q22) q75
                                                           have q77 := Tropic.Op.scaleMul _ _ _ q72 _ _ (Tropic.Op.divRow q6 q8 q17) (Tropic.Op.oneRow q6)
                                                           let q78 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                           have q79 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q78
                                                           have q80 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 (@Eq.refl Bool true)
                                                           let q81 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q78
                                                           have q82 := Tropic.X.NF.scale q6 q21 q72 q81 q81 0 1 0 0 (@Eq.refl Bool true) q77 (Tropic.X.NF.atom q6 q21) q80
                                                           have q83 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q63 q74
                                                           have q84 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q85 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q74
                                                           have q86 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q78) q74 q81 (@Cash.Proof.z (Hy ℝ)
                                                             (Tropic.X.NF.setup q6)) q74 q84 q85
                                                           have q87 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q86 q83
                                                           have q88 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q71 q72) q76 q82 q87
                                                           have q89 := @RTrop.le z.G (|Slip.pay x j| - q3) (1 / tier z 9)
                                                           have q90 := Tropic.Op.leSub q6 q71 q72
                                                           have q91 := Iff.mp q89 (g j)
                                                           have q92 := (Iff.mp q90 (by exact_mod_cast q91) : (Tropic.Good q6 true true (Tropic.Op.sub q6 q71 q72)))
                                                           have q93 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q94 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
                                                           have q95 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q84 q73 q94
                                                           have q96 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q93 q95 q94
                                                           have q97 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q19 _ _ _ q88 q92) q96
                                                           have q99 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q101 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q59
                                                           have q102 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q6) q81 q59 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q78) (@Cash.Proof.z (Hy ℝ)
                                                             (Tropic.X.NF.setup q6)) q59 q84 q101
                                                           have q103 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q62) q59
                                                           have q104 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q102 q103
                                                           have q105 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q56 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q106 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q63 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 2, 0⟩) q56) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
                                                             (⟨0, 1, 0⟩) q62) q59 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q74 q74 q93 q105 q85
                                                           have q111 := fun (q109 : ¬Tropic.Cmp q6 q10 q13 q8) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q6 q14 _ q10 q43 (@Tropic.Mag.forceOut q6 q24 q14 q10 q8 _
                                                             (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) q13 _ (Tropic.spot_intro q6 q24 1 q13 13 rfl rfl) q109 q11 _ q31 q32))
                                                           have q112 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q13) (Classical.byContradiction q111)
                                                           have q113 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q8 q23) (@Iff.refl _) q112
                                                           have q116 := fun (q114 : Tropic.Good q6 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q6 true true q19) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q19) (@And.left _ _
                                                             (@Q_large _)) (Tropic.Step.of_zero q6 q19 true q114)
                                                           have q118 := Tropic.Mag.ofUnit _ _ q14 _ (Tropic.Mag.negUnit _ _ _ q34)
                                                           have q119 := Tropic.Mag.scaleLB q6 q24 q14 q19 (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.spot_intro q6 q24 7 q20 13 rfl rfl)
                                                           have q120 := Tropic.Mag.plus q6 q24 q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q118 (Tropic.Pack.spot (Nat.pow 13 7)) q119
                                                           have q122 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q24 8 q19 13 rfl rfl) _ _ (Tropic.spot_intro q6 q24 7 q20 13 rfl rfl) (Tropic.Step.cost_lb q6 q19) q116
                                                             (Tropic.Mag.rootMark q6 q28)
                                                           have q125 := fun (q123 : Tropic.Good q6 false false q20) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q123)
                                                           have q127 := @Iff.mp _ (¬Tropic.Cmp q6 q28 q19 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                           have q128 := Tropic.checked q6 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 13 7)))))) 13 rfl rfl
                                                           have q130 := fun (q121 : Tropic.Cmp q6 q28 q20 q8) => have q126 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 7 q20 13 rfl rfl) _ _
                                                             (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) q121 q125 (Tropic.Mag.rootMark q6 q28) :); have q129 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) _ _
                                                             (Tropic.spot_intro q6 q24 8 q19 13 rfl rfl) q127 q11 _ (Tropic.Mag.plus _ _ _ _ q122 _ q126) q128 :); (Tropic.Mag.finish _ _ q129 :)
                                                           have q131 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q24 7 q20 13 rfl rfl) _ _ (Tropic.spot_intro q6 q24 8 q19 13 rfl rfl) (Tropic.Step.cost_ub _ _ q130) q125
                                                             (Tropic.Mag.twoMark q6 q14)
                                                           have q136 := fun (q108 : Tropic.Promo q6 true q19 q23) => have q117 := (Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q108) q116 :);
                                                             have q132 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q24 8 q19 13 rfl rfl) _ _ (Tropic.spot_intro q6 q24 11 q23 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q108) q116
                                                             (Tropic.Mag.twoMark q6 q14) :); have q133 := (Tropic.Mag.plus _ _ _ _ q120 _ (Tropic.Mag.plus _ _ _ _ q131 _ q132) :); have q134 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                             (Tropic.spot_intro q6 q24 11 q23 13 rfl rfl) _ _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) q113 q117 _ q133 (@Tropic.checked q6 q24 _ 13 rfl (@Eq.refl Bool true)) :);
                                                             (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q43 q134) :)
                                                           let q137 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                           let q138 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q137
                                                           have q139 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q138
                                                           have q140 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q73 q139
                                                           have q141 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q13 q22) (Tropic.X.NF.atom q6 q13) (Tropic.X.NF.atom q6 q22) q140
                                                           have q142 := Tropic.X.D.lack q6 q19 true q23 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q138 q74) q141 q136
                                                           have q143 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q137 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q144 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q143 q73 q94
                                                           have q145 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q12 q19)) (Tropic.Op.eqSub q6 q12 q19) (And.left (And.right (Ej_trigger 0)))
                                                           have q146 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
                                                             (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           let q147 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                           have q148 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q147)
                                                           have q149 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q146 q148
                                                           have q150 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q12 q19) (Tropic.X.NF.atom q6 q12) (Tropic.X.NF.atom q6 q19) q149
                                                           have q151 := Tropic.X.D.good _ _ q19 _ _ _ q150 (Tropic.Step.of_zero _ _ false q145)
                                                           have q152 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q137 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q153 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q147)
                                                           have q154 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q152 q153
                                                           have q155 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q12 q13) (Tropic.X.NF.atom q6 q12) (Tropic.X.NF.atom q6 q13) q154
                                                           have q156 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q12 q13)) (Tropic.Op.leSub q6 q12 q13) (@And.left _ _ (@Ej_trigger _))
                                                           have q157 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q147 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q158 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q157 q152 q94
                                                           have q159 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q19 _ _ _ q155 q156) q158
                                                           have q160 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q138
                                                           have q161 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q147) q138 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
                                                             (⟨1, 0, 0⟩) q147) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q138 q157 q160
                                                           let q162 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                             (Tropic.X.NF.setup q6)))
                                                           have q163 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q162 q138
                                                           have q164 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q161 q163
                                                           have q165 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q162 q59
                                                           have q166 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q152 q101
                                                           have q167 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q166 q165
                                                           have q168 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q142 q144) (Tropic.X.D.plus _ _ _ _ _ _ q151 q159 q164) q167
                                                           have q169 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q162
                                                           have q170 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q6) q162 q59 q74 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q162 q73 q169
                                                           have q180 := Tropic.Mag.scaleLB _ _ q28 _ _ (Tropic.spot_intro q6 q24 7 q20 13 rfl rfl)
                                                           have q186 := Tropic.checked q6 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 13 8))))))) 13 rfl rfl
                                                           let q189 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                           have q191 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q189 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q192 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q189 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           let q193 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                           let q194 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q193
                                                           have q195 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q194
                                                           have q196 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q192 q195
                                                           have q197 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q7 q17) (Tropic.X.NF.atom q6 q7) (Tropic.X.NF.atom q6 q17) q196
                                                           have q199 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q193 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q200 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q199 q192 q94
                                                           have q201 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q193)
                                                           have q202 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q192 q201
                                                           have q204 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q193 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q205 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q204 q148
                                                           have q206 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q12 q7) (Tropic.X.NF.atom q6 q12) (Tropic.X.NF.atom q6 q7) q205
                                                           have q207 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q12 q7)) (Tropic.Op.leSub q6 q12 q7) (@And.left _ _ (@Ej_trigger _))
                                                           have q208 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q204 q157 q94
                                                           have q209 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q19 _ _ _ q206 q207) q208
                                                           have q210 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q162 q194
                                                           have q211 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q194 q162)
                                                           have q212 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q210 q157 q211
                                                           have q213 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q162
                                                           have q214 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q6) q194 q162 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q193) (@Cash.Proof.z (Hy ℝ)
                                                             (Tropic.X.NF.setup q6)) q162 q204 q213
                                                           have q222 := fun (q1 : ¬|Slip.pay x j| ≤ 2 * q3) => have q69 := (fun (q67 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q53 q54)) => q1 (@Iff.mpr _ _ (@RTrop.le _ _ _)
                                                             (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q53 q54) (@Tropic.Step.sign_cover q6 _ q67))) :); have q70 := (Tropic.X.D.good _ _ q19 _ _ _ q66 (Classical.byContradiction q69) :);
                                                             have q174 := (fun (q52 : ¬Tropic.Cmp q6 q28 q19 q21) => have q98 := (Tropic.X.D.small _ true _ true _ _ (Tropic.X.NF.atom q6 q21) q52 :);
                                                             have q100 := (Tropic.X.D.negate q6 true q19 q81 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q78) q98 q99 :); have q107 := (Tropic.X.D.plus _ _ _ _ _ _ q70
                                                             (Tropic.X.D.plus _ _ _ _ _ _ q100 q97 q104) q106 :); have q171 := (Tropic.X.D.plus q6 true q19 q74 (@Cash.Proof.node (Hy ℝ)
                                                             (Tropic.X.NF.setup q6) q162 q59) q162 q107 q168 q170 :); have q172 := (Tropic.X.D.doneNeg _ _ _ _ _ q171 (Tropic.X.NF.atom q6 q19) q146 :); (@Iff.mp (0 < q19)
                                                             (¬Tropic.Good q6 true true q19) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q19) (@And.left _ _ (@Q_large _)) q172 :) :); have q177 := (fun (q51 : Tropic.Good q6 false false q17) =>
                                                             have q175 := (Iff.mpr (Tropic.Step.inv_good q6 q17 q21 rfl false false) q51 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q174) q116 q175 :) :);
                                                             have q178 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q24 9 q17 13 rfl rfl) _ _ (Tropic.spot_intro q6 q24 10 q21 13 rfl rfl) (@Eq.refl (Hy ℝ) q21) q177 :);
                                                             have q179 := (Tropic.Mag.ofUnit _ _ q28 _ (Tropic.Mag.negUnit _ _ _ q178) :); have q188 := (fun (q50 : Tropic.Promo q6 true q19 q17) => have q181 := (Tropic.Mag.plus _ _ _ _
                                                             (@Tropic.Mag.times q6 q24 q28 _ (@Tropic.Mag.weak q6 q24 q28 q28 q20 _ (Tropic.spot_intro q6 q24 7 q20 13 rfl rfl) q19 _ (Tropic.spot_intro q6 q24 8 q19 13 rfl rfl)
                                                             (Tropic.Step.cost_ub _ _ q130) q125 (Tropic.Mag.rootMark q6 q28)) 2) _ (@Tropic.Mag.plus q6 q24 q28 _ (@Tropic.Mag.weak q6 q24 q28 q28 q19 _
                                                             (Tropic.spot_intro q6 q24 8 q19 13 rfl rfl) q17 _ (Tropic.spot_intro q6 q24 9 q17 13 rfl rfl) (@Tropic.Step.promo_cmp q6 q19 q17 _ q50) q116 (Tropic.Mag.rootMark q6 q28)) _
                                                             (@Tropic.Mag.weak q6 q24 q28 q28 q19 _ (Tropic.spot_intro q6 q24 8 q19 13 rfl rfl) q21 _ (Tropic.spot_intro q6 q24 10 q21 13 rfl rfl) (Classical.byContradiction q174) q116
                                                             (Tropic.Mag.rootMark q6 q28))) :); have q182 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q179 _ q180) _ q181 :); have q183 := (Tropic.Mag.forceMark _ _ _ _ _
                                                             (Tropic.spot_intro q6 q24 7 q20 13 rfl rfl) _ q182 (@Tropic.checked q6 q24 _ 13 rfl (@Eq.refl Bool true)) :); have q184 := (Tropic.Mag.marked q6 q24 q28 q19 (Tropic.Pack.spot
                                                             (Nat.pow 13 7)) (Tropic.spot_intro q6 q24 7 q20 13 rfl rfl) q183 :); have q185 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q34) _
                                                             (Tropic.Mag.plus _ _ _ _ q184 _ q122) :); have q187 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) _ _
                                                             (Tropic.spot_intro q6 q24 8 q19 13 rfl rfl) q127 q11 _ q185 q186 :); (Tropic.Mag.finish _ _ q187 :) :); have q190 := (Tropic.X.D.lack q6 q19 true q17 (@Cash.Proof.leaf (Hy ℝ)
                                                             (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q189) (Tropic.X.NF.atom q6 q17) q188 :); have q218 := (fun (q49 : ¬Tropic.Promo q6 true q19 q18) =>
                                                             have q198 := (Tropic.X.D.lack q6 q19 true q18 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q194 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q189)) q197 q49 :);
                                                             have q203 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q190 q191) (Tropic.X.D.negate _ _ _ _ _ q198 q200) q202 :); have q215 := (Tropic.X.D.plus _ _ _ _ _ _ q203
                                                             (Tropic.X.D.plus _ _ _ _ _ _ q151 q209 q212) q214 :); have q216 := (Tropic.X.D.doneNeg _ _ _ _ _ q215 (Tropic.X.NF.atom q6 q19) q146 :); (@Iff.mp (0 < q19)
                                                             (¬Tropic.Good q6 true true q19) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q19) (@And.left _ _ (@Q_large _)) q216 :) :); have q219 := (Tropic.Step.promo_cmp _ _ _ _
                                                             (Classical.byContradiction q218) :); have q220 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 6 q18 13 rfl rfl) _ _ (Tropic.spot_intro q6 q24 0 q8 13 rfl rfl) q48
                                                             (Tropic.Step.cmp_link _ q28 _ _ q219 q116) _ (@Tropic.Mag.plus q6 q24 q14 _ q120 _ (@Tropic.Mag.plus q6 q24 q14 _ q131 _ (@Tropic.Mag.weak q6 q24 q14 q28 q19 _
                                                             (Tropic.spot_intro q6 q24 8 q19 13 rfl rfl) q18 _ (Tropic.spot_intro q6 q24 6 q18 13 rfl rfl) q219 q116 (Tropic.Mag.twoMark q6 q14)))) (@Tropic.checked q6 q24 _ 13 rfl
                                                             (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q43 q220) :)
                                                           exact Classical.byContradiction q222)⟩
