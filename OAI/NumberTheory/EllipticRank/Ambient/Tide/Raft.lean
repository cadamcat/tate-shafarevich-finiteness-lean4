-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Ambient.Tide.Anchor

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
variable (z : Run)

lemma by_unit {d : z.G.R} {w : ℝˢ}
    (h : d.val =ₐ[z.G.v] z.strings * w) :
    (d / z.base.unit).val =ₐ[z.G.v] w := by
  have l : (d / z.base.unit).val =ₐ[z.G.v] d.val / z.strings := by
    have e : d / z.base.unit = z.G.res (d.val / z.strings) := by
      rw [z.unit,Scale.res_div d.mod z.strings_spec.2.2 (by (set_option backward.isDefEq.respectTransparency false in
                                                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                             let q6 := Tropic.Step.one q5
                                                             have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => strings z) (Tropic.fork q5 1 (fun h => q6) fun h => Tropic.Op.sub q5 q6 (strings z)) }) 2
                                                               (Tropic.Op.sub q5 q6 (strings z)) 7 rfl rfl
                                                             have q10 := @Iff.mp (1 ≤ strings z) (Tropic.Good q5 true true (Tropic.Op.sub q5 q6 (strings z))) (Tropic.Op.leSub q5 q6 (strings z)) (@And.left _ _ (@strings_spec z))
                                                             have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => strings z) (Tropic.fork q5 1 (fun h => q6) fun h => Tropic.Op.sub q5 q6 (strings z)) }) 0
                                                               (strings z) 7 rfl rfl
                                                             have q15 := fun (q8 : ¬Tropic.Promo q5 true q6 (strings z)) => have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                                               (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q11 q8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q9 q10) :);
                                                               have q13 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q6 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) _ _
                                                               (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 1 q6 7 rfl rfl) (@Tropic.Op.subRow q5 q6 _))) _ q12 :);
                                                               (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q5 _ 1 q6 7 rfl rfl) _ q13 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.pos_one q5) :)
                                                             have q16 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q15)
                                                             have q18 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => strings z) (Tropic.fork q5 1 (fun h => q6) fun h => Tropic.Op.sub q5 q6
                                                               (strings z)) }) 1 q6 7 rfl rfl
                                                             have q20 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => strings z) (Tropic.fork q5 1 (fun h => q6) fun h => Tropic.Op.sub q5 q6 (strings z)) })
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                                             have q22 := fun (q1 : ¬¬Scale.Tiny (G z) (strings z)) => have q3 := (fun (q2 : ¬¬Grow (Scale.v (G z)) 1 (strings z)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :);
                                                               have q7 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (G z)) q6 (strings z)) (@Iff.refl _) (Classical.byContradiction q3) :); have q17 := (Tropic.Step.cmp_link _
                                                               (Tropic.Step.two q5) _ _ q16 (Tropic.Step.cmp_z _ _ _ _ q7) :); have q19 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ q18 _ _ q11 q16 (Tropic.Step.cmp_z _ _ _ _ q7)
                                                               (Tropic.Mag.twoMark q5 (Scale.v (G z))) :); have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q18 q7 q17 _ q19 q20 :); (Tropic.Mag.finish _ _ q21 :)
                                                             exact Classical.byContradiction q22)),Scale.res_val]
    rw [e]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Scale.v (G z)
     let q3 := Scale.R.val d / strings z
     let q4 := Scale.R.val (Scale.res (G z) q3)
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Tropic.Step.one q7
     have q11 := fun (q9 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q9)
     let q13 := q3 - q4
     let q14 := q4 - q3
     let q15 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q8) (Tropic.fork q7 2 (fun h => q14) fun h => q3)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h =>
       strings z) fun h => Tropic.Op.inv q7 (strings z)) (Tropic.fork q7 6 (fun h => Scale.R.val d) (Tropic.fork q7 7 (fun h => Tropic.Op.sub q7 q8 (strings z)) fun h => q4))) }
     have q16 := Tropic.spot_intro q7 q15 7 (Tropic.Op.sub q7 q8 (strings z)) 13 rfl rfl
     have q17 := @Iff.mp (1 ≤ strings z) (Tropic.Good q7 true true (Tropic.Op.sub q7 q8 (strings z))) (Tropic.Op.leSub q7 q8 (strings z)) (@And.left _ _ (@strings_spec z))
     have q18 := Tropic.spot_intro q7 q15 4 (strings z) 13 rfl rfl
     have q22 := fun (q12 : ¬Tropic.Promo q7 true q8 (strings z)) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q18 q12) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 7))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q16 q17) :); have q20 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 _ _ q8 _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 7 _ 13 rfl rfl) _ _
       (@Tropic.spot_intro q7 _ 4 _ 13 rfl rfl) q8 _ (@Tropic.spot_intro q7 _ 1 q8 13 rfl rfl) (@Tropic.Op.subRow q7 q8 _))) _ q19 :);
       (Tropic.Lin.finish q7 q15 true q8 true (Tropic.Pack.spot (Nat.pow 13 1)) (@Tropic.spot_intro q7 _ 1 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot
          (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))) q20 0
          (@Tropic.checked q7 q15 _ 13 rfl rfl) (Tropic.Step.pos_one q7) :)
     have q23 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q22)
     let q24 := Tropic.Step.two q7
     have q25 := Tropic.spot_intro q7 q15 5 (Tropic.Op.inv q7 (strings z)) 13 rfl rfl
     have q26 := Tropic.Mag.ofInv _ _ _ _ q18 _ _ q25 (@Eq.refl (Hy ℝ) (Tropic.Op.inv q7 (strings z))) (Tropic.Step.cmp_link _ q24 _ _ q23 q11)
     have q27 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q26)
     have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q2 _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 1 q8 13 rfl rfl))) _ q27
     have q29 := Tropic.spot_intro q7 q15 6 (Scale.R.val d) 13 rfl rfl
     have q34 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q7 q15 1 q8 13 rfl rfl) _ _ q18 q23 q11 (Tropic.Mag.twoMark q7 q2)
     have q37 := fun (q5 : ¬Tropic.Cmp q7 q2 q3 q8) => have q32 := (fun (q30 : Tropic.Good q7 false false (Scale.R.val d)) => have q31 := (Tropic.Step.prod_left q7 (Scale.R.val d) (Tropic.Op.inv q7 (strings z)) q3 (Tropic.Op.divRow q7
       (Scale.R.val d) (strings z)) q30 :); (Tropic.Step.cmp_z _ _ _ _ q5 q31 :) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ (Tropic.spot_intro q7 q15 1 q8 13 rfl rfl) (@Scale.R.mod (G z) d) q32 (Tropic.Mag.rootMark q7 q2) :);
       have q35 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q15 q2 _ (@Tropic.Mag.ofMul q7 q15 _ _ (@Tropic.spot_intro q7 q15 6 _ 13 rfl rfl) _ _ q25 q3 _ (@Tropic.spot_intro q7 q15 3 q3 13 rfl rfl) (@Tropic.Op.divRow q7 _ _)
       (@Tropic.Step.cmp_z q7 q2 q3 q8 q5))) _ (Tropic.Mag.plus _ _ _ _ q33 _ q34) :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 1 q8 13 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 3 q3 13 rfl rfl) q5 q11 _
       (Tropic.Mag.plus _ _ _ _ q28 _ q35) (@Tropic.checked q7 q15 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q36 :)
     have q38 := Tropic.Op.impApp _ _ (@Scale.res_approx (G z) q3) (Classical.byContradiction q37)
     have q39 := @Iff.mp _ (¬Tropic.Cmp q7 q2 q8 q13) (@Iff.refl _) q38
     have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 q14 _ (Tropic.spot_intro q7 q15 2 q14 13 rfl rfl) q3 _ (@Tropic.spot_intro q7 q15 3 q3 13 rfl rfl) q4 _
       (@Tropic.spot_intro q7 q15 8 q4 13 rfl rfl) (@Tropic.Op.subRow q7 q4 q3))) _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 q13 _ (@Tropic.spot_intro q7 q15 0 q13 13 rfl rfl) q4 _
       (@Tropic.spot_intro q7 q15 8 q4 13 rfl rfl) q3 _ (@Tropic.spot_intro q7 q15 3 q3 13 rfl rfl) (@Tropic.Op.subRow q7 q3 q4)))
     have q51 := fun (q1 : ¬AlmostEq q2 q4 q3) => have q45 := (fun (q44 : ¬Tropic.Cmp q7 q2 q8 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q44) :); have q46 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q11 :);
       have q48 := (fun (q40 : ¬Tropic.Cmp q7 q24 q14 q13) => have q42 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q15 0 q13 13 rfl rfl) q40 :); have q43 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ false q14 _ q41) (Tropic.Pack.spot (Nat.pow 13 0)) q42 :); (Tropic.Lin.finish q7 q15 false q14 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q7 q15 2 q14 13 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))) (Tropic.Pack.spot (Nat.pow 13 0))) q43 0 (@Tropic.checked q7 q15 _ 13 rfl rfl) q46 :) :);
       have q49 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q46 :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q39 q49 _
       (@Tropic.Mag.plus q7 q15 q2 _ (@Tropic.Mag.weak q7 q15 q2 q2 q8 _ (Tropic.spot_intro q7 q15 1 q8 13 rfl rfl) q14 _ (Tropic.spot_intro q7 q15 2 q14 13 rfl rfl) (Classical.byContradiction q45) q11 (Tropic.Mag.rootMark q7 q2)) _
       (@Tropic.Mag.weak q7 q15 q2 q24 q14 _ (Tropic.spot_intro q7 q15 2 q14 13 rfl rfl) q13 _ (Tropic.spot_intro q7 q15 0 q13 13 rfl rfl) (Classical.byContradiction q48) q46 (Tropic.Mag.twoMark q7 q2)))
       (@Tropic.checked q7 q15 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :)
     exact Classical.byContradiction q51)
  refine l.trans ?_
  have m : z.G.Mod z.strings⁻¹ := by (set_option backward.isDefEq.respectTransparency false in
                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                      let q5 := Tropic.Step.one q4
                                      have q6 := Tropic.Step.inv_good q4 (strings z) ((strings z)⁻¹) rfl false false
                                      have q10 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => (strings z)⁻¹) (Tropic.fork q4 2 (fun h => strings z) fun h => Tropic.Op.sub q4 q5
                                        (strings z)) }) 0 q5 9 rfl rfl
                                      have q11 := Tropic.Mag.ofUnit _ _ (Scale.v (G z)) _ (Tropic.Mag.ofOne _ _ _ q10)
                                      have q12 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => (strings z)⁻¹) (Tropic.fork q4 2 (fun h => strings z) fun h => Tropic.Op.sub q4 q5
                                        (strings z)) }) 2 (strings z) 9 rfl rfl
                                      have q13 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => (strings z)⁻¹) (Tropic.fork q4 2 (fun h => strings z) fun h => Tropic.Op.sub q4 q5
                                        (strings z)) }) 1 ((strings z)⁻¹) 9 rfl rfl
                                      have q17 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => (strings z)⁻¹) (Tropic.fork q4 2 (fun h => strings z) fun h => Tropic.Op.sub q4 q5
                                        (strings z)) }) 3 (Tropic.Op.sub q4 q5 (strings z)) 9 rfl rfl
                                      have q18 := @Iff.mp (1 ≤ strings z) (Tropic.Good q4 true true (Tropic.Op.sub q4 q5 (strings z))) (Tropic.Op.leSub q4 q5 (strings z)) (@And.left _ _ (@strings_spec z))
                                      have q22 := fun (q16 : ¬Tropic.Promo q4 true q5 (strings z)) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (@Tropic.Lin.ofNotPromo q4 _ q5 _ _ _ q12 q16)
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q17 q18) :); have q20 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q5 _ (@Tropic.Lin.radd q4 _ _ _
                                        (@Tropic.spot_intro q4 _ 3 _ 9 rfl rfl) _ _ q12 q5 _ q10 (@Tropic.Op.subRow q4 q5 _))) _ q19 :);
                                        (Tropic.Lin.finish q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => (strings z)⁻¹) (Tropic.fork q4 2 (fun h => strings z) fun h => Tropic.Op.sub q4 q5
                                           (strings z)) }) true q5 true (Tropic.Pack.spot (Nat.pow 9 0)) q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))) q20 0
                                           (@Tropic.checked q4 _ _ 9 rfl rfl) (Tropic.Step.pos_one q4) :)
                                      have q23 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q22)
                                      have q26 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => (strings z)⁻¹) (Tropic.fork q4 2 (fun h => strings z) fun h => Tropic.Op.sub q4 q5
                                        (strings z)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 9 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))))) 9 rfl rfl
                                      have q28 := fun (q1 : ¬Scale.Mod (G z) (strings z)⁻¹) => have q8 := (fun (q2 : Tropic.Good q4 false false (strings z)) => Tropic.Step.cmp_z q4 (Scale.v (G z)) ((strings z)⁻¹) q5 q1 (Iff.mpr q6 q2) :);
                                        have q9 := (Tropic.Step.cmp_link q4 (Scale.v (G z)) (strings z) q5 (And.right (@And.right _ _ (@strings_spec z))) q8 :); have q14 := (Tropic.Mag.ofInv _ _ _ _ q12 _ _ q13 (@Eq.refl (NSA.Obj.El
                                        (fixed ℝ)) ((strings z)⁻¹)) q8 :); have q15 := (Tropic.Mag.ofUnit _ _ (Scale.v (G z)) _ (Tropic.Mag.negUnit _ _ _ q14) :); have q24 := (Tropic.Mag.weak _ _ _
                                        (Tropic.Step.two q4) _ _ q10 _ _ q12 q23 q9 (Tropic.Mag.twoMark q4 (Scale.v (G z))) :); have q25 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q11 2) _ (Tropic.Mag.plus _ _ _ _ q15 _ q24) :);
                                        have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q13 q1 q9 _ q25 q26 :); (Tropic.Mag.finish _ _ q27 :)
                                      exact Classical.byContradiction q28)
  have k := h.mul_left m
  rw [inv_mul_cancel_left₀ (by (set_option backward.isDefEq.respectTransparency false in
                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                let q7 := Tropic.Step.one q4
                                have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q7 (strings z)) (Tropic.fork q4 1 (fun h => strings z) fun h => q7) }) 1 (strings z) 7 rfl rfl
                                have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q7 (strings z)) (Tropic.fork q4 1 (fun h => strings z) fun h => q7) }) 0 (Tropic.Op.sub q4 q7
                                  (strings z)) 7 rfl rfl
                                have q10 := @Iff.mp (1 ≤ strings z) (Tropic.Good q4 true true (Tropic.Op.sub q4 q7 (strings z))) (Tropic.Op.leSub q4 q7 (strings z)) (@And.left _ _ (@strings_spec z))
                                have q14 := fun (q1 : ¬strings z ≠ 0) => have q5 := (fun (q2 : ¬Tropic.Good q4 false false (strings z)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :); have q6 := (Tropic.Step.of_zero q4 (strings z) true
                                  (Classical.byContradiction q5) :); have q11 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q8 q6) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 7 0))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q10) :); have q12 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero _ _ _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _
                                  (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q11 :);
                                  (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ q12 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.pos_one q4) :)
                                exact Classical.byContradiction q14))] at k
  rwa [div_eq_inv_mul]

variable [PrismAPI] [z.toPlayhouse.OffBook] {p : HPrime}

abbrev raft (X : z.cfg.soil p) := (z.lock z.mast z.halyard X).image z.pull
abbrev raft₂ (X : z.cfg.ground p) := (z.lock z.masts z.braces X).image z.draws

omit [z.toPlayhouse.OffBook] in
private lemma legal_lock_im {I : NSA.Obj.{0}}
    {R T : z.feed.sig.Wire}
    (a : ∀ p, z.cfg.Land p I → z.H.Zone R) (ha : Legal a) (b : z.Via R T) :
    Legal (fun p X => (a p X).image b) := by exact fun I_1 => plot_fun fun J r x a_1 => plot_fun fun J_1 r x_1 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image J_1) (legal_auto R J_1)) (legal_auto T J_1)) (Plot.app (Plot.app
                                               (ha J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (legal_auto b J_1)

lemma legal_raft : Legal (@raft z _ _) := by
  exact z.legal_lock_im _ (z.lock_legal z.aboard z.halyard) _

lemma legal_raft₂ : Legal (@raft₂ z _ _) := by
  exact z.legal_lock_im _ (z.lock_legal z.together z.braces) _

variable [z.Starry]

lemma raft_le (X : z.cfg.soil p) : z.raft X ≤ z.fleet p :=
  (Zone.image_mono _ (z.lock_le z.aboard ..)).trans (z.anchor p).onto.le

lemma raft₂_le (X : z.cfg.ground p) : z.raft₂ X ≤ (z.fleet p).prod (z.fleet p) :=
  (Zone.image_mono _ (z.lock_le z.together ..)).trans (z.anchors p).onto.le

lemma raft_sea (hp : z.cfg.Has p) : z.raft (p := p) z.cfg.sea = ⊥ := by
  rw [raft,z.lock_sea z.laden hp,Zone.image_bot]

variable [Spectrum.WAPI] (g : Provisions z.p)
include g

lemma raft_earth (hp : z.cfg.Has p) : z.raft (p := p) z.cfg.earth = z.fleet p := by
  rw [raft,z.lock_earth g z.laden hp,(z.anchor p).onto]

lemma raft_dim (hp : z.cfg.Has p) {X : z.cfg.soil p} (h : z.cfg.sea ≤ X) :
    ((z.raft X).dim/z.base.unit).val =ₐ[z.G.v] z.cfg.vol z.cfg.sea (X ⊓ z.cfg.earth) := by
  rw [raft,(z.anchor p).dim_image (z.lock_le z.aboard ..)]
  exact z.by_unit (z.weight_lock g z.laden hp h)

lemma raft₂_dim (hp : z.cfg.Has p) {X : z.cfg.ground p} (h : z.cfg.sea ≤ X) :
    ((z.raft₂ X).dim/z.base.unit).val =ₐ[z.G.v] z.cfg.vol z.cfg.sea (X ⊓ z.cfg.earth) := by
  rw [raft₂,(z.anchors p).dim_image (z.lock_le z.together ..)]
  exact z.by_unit (z.weight_lock g z.laden₂ hp h)

end Run

end OAI.NumberTheory.EllipticRank.Casting
