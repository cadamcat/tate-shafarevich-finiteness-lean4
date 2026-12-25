-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Rectangle.SectionPage
public import OAI.NumberTheory.RankCircuits.Rectangle.Fare

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
set_option synthInstance.maxSize 4096

open HX NSA Growth
open Square.Params
open scoped Classical

namespace Hem
variable (z : Sheets true)

/-- Strip package: dimensions and zero heights, tracks with height shift,
radix join lower bound. Use full strip (0 through bar), not just `Width`. -/
class Bound : Prop where
  unit_nonneg : 0 ≤ z.unit
  bound (x) : (z.v x).dim ≤ z.unit * z.B
  dim {x} : (0 ≤ x ∧ x ≤ z.bar) → (z.v x).dim = z.unit * z.G.res x
  height (x) : z.height (z.v x) = 0
  track {x y A} :
    (0 ≤ x ∧ x ≤ z.bar) → (0 ≤ y ∧ y ≤ z.bar) → z.OK A →
    x + z.ht A ≤ₐ[z.sharp.v] y →
    (z.v x).image (z.track A) ≤ z.v y
  split {x y} {m : ℕˢ} :
    (0 ≤ x ∧ x ≤ z.bar) → (0 ≤ y ∧ y ≤ z.bar) →
    0 < m → z.logSize m =ₐ[z.sharp.v] x →
    (z.v x).dim + (z.v y).dim ≤
      (z.v x ⊔ (z.v y).image (z.track (z.natMat m))).dim

variable [Bound z] {x y w : ℝˢ} {A : z.mat} {m : ℕˢ}

lemma track_pass (h : z.Pass x y A) :
    (z.v x).image (z.track A) ≤ z.v y :=
  Bound.track (by (set_option backward.isDefEq.respectTransparency false in
                   let q2 := z.toSettings
                   let q3 := q2.bar
                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                   have q6 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q2.G) (Tropic.Step.one q5)) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                   have q7 := Tropic.Step.cmp_link q5 (Scale.v q2.sharp) (Scale.v q2.G) (Tropic.Step.one q5) (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q6)
                   have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 x q3) }) 3
                     (Tropic.Op.sub q5 x q3) 7 rfl rfl
                   have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 x q3) }) 1 q3 7 rfl rfl
                   have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 x q3) }) 2 x 7 rfl rfl
                   have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q5 x q3)
                   have q13 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q12)
                   have q19 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                   have q20 := @Iff.mp (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q3) q19
                   have q23 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q3 (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                   have q25 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 x q3) }) 0
                     (Tropic.Step.one q5) 7 rfl rfl
                   have q29 := fun (q1 : ¬(0 ≤ x ∧ x ≤ q3)) => have q16 := (fun (q14 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 x q3)) => q1 (@And.intro _ _ (@And.left _ _ (Pass.left h)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 x q3)
                     (@Tropic.Step.sign_cover q5 _ q14))) :); have q17 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q9 (Classical.byContradiction q16) :); have q22 := (fun (q8 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q3 x) =>
                     have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q8) (Tropic.Pack.spot (Nat.pow 7 3)) q17 :); (Tropic.Lin.finish q5
                     ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 x q3) }) true q3 true (Tropic.Pack.spot (Nat.pow 7 1))
                     (@Tropic.spot_intro q5 _ 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q18) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q20 :) :);
                     have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q25 (And.right (Pass.left h)) q24 (Tropic.Mag.rootMark q5
                     (Scale.v (d z.toParams))) :); have q27 := (Tropic.Mag.plus _ _ _ _ q26 _ (@Tropic.Mag.weak q5 _ _ _ q3 _ q10 x _ q11 (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) (@Tropic.Mag.twoMark q5 _)) :);
                     have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d _))) q7 _ q27
                     (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q28 :)
                   exact Classical.byContradiction q29)) (by (set_option backward.isDefEq.respectTransparency false in
                                                              let q2 := z.toSettings
                                                              let q3 := q2.bar
                                                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                              let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                              have q6 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q2.G) (Tropic.Step.one q5)) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                                                              have q7 := Tropic.Step.cmp_link q5 (Scale.v q2.sharp) (Scale.v q2.G) (Tropic.Step.one q5) (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                              have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => y) fun h =>
                                                                Tropic.Op.sub q5 y q3) }) 3 (Tropic.Op.sub q5 y q3) 7 rfl rfl
                                                              have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => y) fun h =>
                                                                Tropic.Op.sub q5 y q3) }) 1 q3 7 rfl rfl
                                                              have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => y) fun h =>
                                                                Tropic.Op.sub q5 y q3) }) 2 y 7 rfl rfl
                                                              have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q5 y q3)
                                                              have q13 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                                              have q19 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                              have q20 := @Iff.mp (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q3) q19
                                                              have q23 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q3 (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                                              have q25 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => y) fun h =>
                                                                Tropic.Op.sub q5 y q3) }) 0 (Tropic.Step.one q5) 7 rfl rfl
                                                              have q29 := fun (q1 : ¬(0 ≤ y ∧ y ≤ q3)) => have q16 := (fun (q14 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 y q3)) => q1 (@And.intro _ _ (@And.left _ _ (Pass.right h))
                                                                (@Iff.mpr _ _ (@Tropic.Op.leSub q5 y q3) (@Tropic.Step.sign_cover q5 _ q14))) :); have q17 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q9 (Classical.byContradiction q16) :);
                                                                have q22 := (fun (q8 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q3 y) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                                                (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q8) (Tropic.Pack.spot (Nat.pow 7 3)) q17 :); (Tropic.Lin.finish q5
                                                                ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => y) fun h =>
                                                                Tropic.Op.sub q5 y q3) }) true q3 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q18) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q20 :) :);
                                                                have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q25 (And.right
                                                                (Pass.right h)) q24 (Tropic.Mag.rootMark q5 (Scale.v (d z.toParams))) :); have q27 := (Tropic.Mag.plus _ _ _ _ q26 _ (@Tropic.Mag.weak q5 _ _ _ q3 _ q10 y _ q11
                                                                (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) (@Tropic.Mag.twoMark q5 _)) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d _))) q7 _ q27
                                                                (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q28 :)
                                                              exact Classical.byContradiction q29)) h.ok h.covers

set_option maxHeartbeats 4000000 in
lemma dim_weld (hx : 0 ≤ x ∧ x ≤ z.bar) (hy : 0 ≤ y ∧ y ≤ z.bar)
    (hw : 0 ≤ w ∧ w ≤ z.bar) (d : x + y =ₐ[z.sharp.v] w) :
    (z.v w).dim = (z.v x).dim + (z.v y).dim := by
  rw [Bound.dim hw,Bound.dim hx,Bound.dim hy, ← mul_add]
  congr 1
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toSettings
   let q3 := q2.G
   let q4 := Scale.res q3 w
   let q5 := Scale.res q3 x
   let q6 := Scale.res q3 y
   let q7 := q5 + q6
   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
   let q11 := Scale.v q3
   let q12 := Tropic.Step.one q10
   let q14 := Scale.R.val q6
   let q15 := y - q14
   let q17 := Tropic.Step.two q10
   let q18 := Scale.R.val q4
   let q19 := Scale.R.val q5
   let q20 := Tropic.Op.sub q10 q18 (q19 + q14)
   let q21 := x + y - w
   let q22 := w - q18
   let q23 := x - q19
   let q24 := q2.bar
   let q25 : (Tropic.Basis q10) := { base := 27, env := Tropic.fork q10 9 (Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => y) (Tropic.fork q10 2 (fun h => q18) (Tropic.fork q10 3 (fun h => q15) fun h =>
                                       q20))) (Tropic.fork q10 6 (Tropic.fork q10 5 (fun h => q19) fun h => q14) (Tropic.fork q10 7 (fun h => q19 + q14) (Tropic.fork q10 8 (fun h => x) fun h => x + y)))) (Tropic.fork q10 14
     (Tropic.fork q10 11 (Tropic.fork q10 10 (fun h => q21) fun h => w) (Tropic.fork q10 12 (fun h => q22) (Tropic.fork q10 13 (fun h => q23) fun h => Tropic.Step.cost q10 q11))) (Tropic.fork q10 17 (Tropic.fork q10 15 (fun h => q11)
     (Tropic.fork q10 16 (fun h => q24) fun h => Scale.v q2.h)) (Tropic.fork q10 18 (fun h => Tropic.Step.cost q10 (Scale.v q2.h)) (Tropic.fork q10 19 (fun h => Tropic.Op.sub q10 x q24) fun h => Tropic.Op.sub q10 y q24)))) }
   have q26 := Tropic.spot_intro q10 q25 7 (q19 + q14) 27 rfl rfl
   have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q25 4 q20 27 rfl rfl) _ _ q26 _ _ (Tropic.spot_intro q10 q25 2 q18 27 rfl rfl) (Tropic.Op.subRow q10 q18 (q19 + q14))
   have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q25 8 x 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 1 y 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 9 (x + y) 27 rfl rfl) rfl
   have q29 := Tropic.Lin.rzPlus _ _ _ q27 _ (Tropic.Lin.rzNeg _ _ _ q28)
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 _ q19 _ (@Tropic.spot_intro q10 _ 5 q19 27 rfl rfl) q14 _ (@Tropic.spot_intro q10 _ 6 q14 27 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 7 _ 27 rfl rfl) rfl) _ q29
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q25 _ (@Tropic.Lin.radd q10 q25 q23 _ (@Tropic.spot_intro q10 q25 13 q23 27 rfl rfl) q19 _ (@Tropic.spot_intro q10 q25 5 q19 27 rfl rfl) x _
     (Tropic.spot_intro q10 q25 8 x 27 rfl rfl) (@Tropic.Op.subRow q10 x q19))) _ (@Tropic.Lin.rzNeg q10 q25 _ (@Tropic.Lin.radd q10 q25 q15 _ (@Tropic.spot_intro q10 q25 3 q15 27 rfl rfl) q14 _
     (@Tropic.spot_intro q10 q25 6 q14 27 rfl rfl) y _ (Tropic.spot_intro q10 q25 1 y 27 rfl rfl) (@Tropic.Op.subRow q10 y q14)))
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q25 _ (@Tropic.Lin.radd q10 q25 q21 _ (@Tropic.spot_intro q10 q25 10 q21 27 rfl rfl) w _ (@Tropic.spot_intro q10 q25 11 w 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 9
     (x + y) 27 rfl rfl) (@Tropic.Op.subRow q10 _ w)) _ (@Tropic.Lin.radd q10 q25 q22 _ (@Tropic.spot_intro q10 q25 12 q22 27 rfl rfl) q18 _ (Tropic.spot_intro q10 q25 2 q18 27 rfl rfl) w _ (@Tropic.spot_intro q10 q25 11 w 27 rfl rfl)
     (@Tropic.Op.subRow q10 w q18))) _ q31
   have q33 := Tropic.Lin.ofZero _ _ false q20 _ (Tropic.Lin.rzPlus _ _ _ q30 _ q32)
   let q40 := Scale.R.val q7
   have q45 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q2.u) q24 q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
   have q46 := Tropic.Step.cmp_link q10 (Scale.v q2.r) q24 q12 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q45)
   have q48 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl)
   have q49 := Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q48)
   have q50 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q2.h) q11 q12) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
   have q51 := Tropic.Step.cmp_link _ q17 _ _ (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q50)
   have q57 := @Iff.mp _ (¬Tropic.Cmp q10 q17 q11 q12) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
   have q58 := Tropic.checked q10 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))))))) 27 rfl rfl
   have q60 := fun (q47 : Tropic.Cmp q10 q17 (Tropic.Step.cost q10 q11) q12) => have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q10 q25 14 _ 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) q47 q51
     (Tropic.Mag.rootMark q10 q17) :); have q53 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q10 q25 14 _ 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q49 _ q52) (@Tropic.checked q10 q25 _ 27 rfl rfl) :);
     have q54 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q25 14 _ 27 rfl rfl) q53 :); have q55 := (Tropic.Mag.plus _ _ _ _ q54 _ (@Tropic.Mag.weak q10 q25 q17 q17 q11 _ (Tropic.spot_intro q10 q25 15 q11 27 rfl rfl) _ _
     (@Tropic.spot_intro q10 q25 14 _ 27 rfl rfl) (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.rootMark q10 q17)) :); have q56 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q48) _ q55 :);
     have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 15 q11 27 rfl rfl) q57 q46 _ q56 q58 :); (Tropic.Mag.finish _ _ q59 :)
   have q61 := Tropic.spot_intro q10 q25 14 (Tropic.Step.cost q10 q11) 27 rfl rfl
   have q62 := Tropic.Mag.weak _ _ _ q17 _ _ q61 _ _ (Tropic.spot_intro q10 q25 15 q11 27 rfl rfl) (Tropic.Step.cost_ub _ _ q60) q51 (Tropic.Mag.twoMark q10 (Scale.v q2.sharp))
   have q63 := Tropic.Mag.plus _ _ _ _ q62 _ (@Tropic.Mag.weak q10 q25 _ _ q11 _ (Tropic.spot_intro q10 q25 15 q11 27 rfl rfl) q12 _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) (@And.right _ _ (@Settings.on_sharp q2))
     (Tropic.Step.cmp_z _ _ _ _ q50) (@Tropic.Mag.rootMark q10 _))
   have q64 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q25 _ _ (@Tropic.Mag.negUnit q10 q25 _ (@Tropic.Mag.ofOne q10 q25 _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl)))) _ q63
   have q65 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q10 q25 14 _ 27 rfl rfl) _ q64 (@Tropic.checked q10 q25 _ 27 rfl rfl)
   have q74 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q11 (Scale.v q2.r)) (Scale.v q2.h))
   have q75 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q74)
   have q76 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q25 16 q24 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) (And.right (Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q45) q75
   have q78 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q25 3 q15 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 6 q14 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 1 y 27 rfl rfl) (Tropic.Op.subRow q10 y q14)
   have q79 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q25 _ (@Tropic.Lin.radd q10 q25 q21 _ (Tropic.spot_intro q10 q25 10 q21 27 rfl rfl) w _ (Tropic.spot_intro q10 q25 11 w 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 9
     (x + y) 27 rfl rfl) (@Tropic.Op.subRow q10 _ w))) _ q78
   have q80 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q25 _ (@Tropic.Lin.radd q10 q25 _ _ (@Tropic.spot_intro q10 q25 19 _ 27 rfl rfl) q24 _ (Tropic.spot_intro q10 q25 16 q24 27 rfl rfl) x _
     (Tropic.spot_intro q10 q25 8 x 27 rfl rfl) (@Tropic.Op.subRow q10 x q24)) _ q28) _ q79
   have q90 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q2.r) (Scale.v q2.h) q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
   have q91 := Tropic.spot_intro q10 q25 17 (Scale.v q2.h) 27 rfl rfl
   have q92 := Tropic.spot_intro q10 q25 18 (Tropic.Step.cost q10 (Scale.v q2.h)) 27 rfl rfl
   have q93 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q11 (Scale.v q2.r)) (Scale.v q2.h))
   have q94 := Tropic.Mag.weak _ _ _ q17 _ _ q91 _ _ q92 (Tropic.Step.cost_lb q10 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q90) q93
   have q95 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q25 _ _ _ (@Tropic.spot_intro q10 q25 18 _ 27 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ _ q74)) _ q94
   have q96 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q25 _ _ q48) _ q95
   have q97 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) _ _ (@Tropic.spot_intro q10 q25 17 _ 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q46 _ q96
     (@Tropic.checked q10 q25 _ 27 rfl rfl)
   have q98 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q25 _ _ q48) _ (@Tropic.Mag.plus q10 q25 _ _ (@Tropic.Mag.marked q10 q25 _ q11 _ q61 (@Tropic.Mag.leftMark q10 _ q11 _ (Tropic.Mag.leftMark _ _ _ _ q74))) _
     (@Tropic.Mag.weak q10 q25 _ q17 q11 _ (Tropic.spot_intro q10 q25 15 q11 27 rfl rfl) _ _ q61 (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q50) q93))
   have q99 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 15 q11 27 rfl rfl) q50 q46 _ q98 q58
   have q112 := Tropic.spot_intro q10 q25 19 (Tropic.Op.sub q10 x q24) 27 rfl rfl
   have q113 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 x q24)) (Tropic.Op.leSub q10 x q24) (@And.right _ _ hx)
   have q123 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzPlus q10 q25 _ (@Tropic.Lin.radd q10 q25 _ _ (@Tropic.spot_intro q10 q25 20 _ 27 rfl rfl) q24 _ (Tropic.spot_intro q10 q25 16 q24 27 rfl rfl) y _
     (Tropic.spot_intro q10 q25 1 y 27 rfl rfl) (@Tropic.Op.subRow q10 y q24)) _ (@Tropic.Lin.rzNeg q10 q25 _ q78))
   have q134 := Tropic.spot_intro q10 q25 20 (Tropic.Op.sub q10 y q24) 27 rfl rfl
   have q135 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 y q24)) (Tropic.Op.leSub q10 y q24) (@And.right _ _ hy)
   have q144 := fun (q73 : ¬Tropic.Cmp q10 q11 w q12) => have q86 := (fun (q81 : Tropic.Promo q10 true w q14) => have q82 := (Tropic.Step.cmp_link _ q17 _ _ (Tropic.Step.promo_cmp _ _ _ _ q81) (Tropic.Step.cmp_z _ _ _ _ q73) :);
     have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q25 6 q14 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) (@Scale.R.mod q3 q6) q82 (Tropic.Mag.rootMark q10 q11) :);
     have q84 := (Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q10 q25 11 w 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 6 q14 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q81) (Tropic.Step.cmp_z _ _ _ _ q73)
     (Tropic.Mag.twoMark q10 q11) :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 11 w 27 rfl rfl) q73 q46 _ (Tropic.Mag.plus _ _ _ _ q83 _ q84)
     (@Tropic.checked q10 q25 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q85 :) :); have q87 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q25 6 q14 27 rfl rfl) q86 :); have q101 := (fun (q88 : Tropic.Cmp q10 q17 w q24) =>
     have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 11 w 27 rfl rfl) q73 q46 _ (@Tropic.Mag.plus q10 q25 _ _ q76 _ (@Tropic.Mag.weak q10 q25 _ q17 w _
     (Tropic.spot_intro q10 q25 11 w 27 rfl rfl) q24 _ (Tropic.spot_intro q10 q25 16 q24 27 rfl rfl) q88 (Tropic.Step.cmp_z _ _ _ _ q73) (@Tropic.Mag.twoMark q10 _))) (@Tropic.checked q10 q25 _ 27 rfl rfl) :);
     have q100 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q89 q97) q99 :); (Tropic.Mag.finish _ _ q100 :) :); have q102 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q25 16 q24 27 rfl rfl) q101 :);
     have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q87 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))) q102 :); have q104 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true w _ q80) _ q103 :); have q108 := (fun (q105 : Tropic.Promo q10 false w q21) => have q106 := (Tropic.Step.cmp_link _ q17 _ _ (Tropic.Step.promo_cmp _ _ _ _ q105) (Tropic.Step.cmp_z _ _ _ _ q73) :);
     have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q25 10 q21 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) d) q106 _ (@Tropic.Mag.plus q10 q25 _ _
     (@Tropic.Mag.strong q10 q25 _ q11 q12 _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) w _ (Tropic.spot_intro q10 q25 11 w 27 rfl rfl) q73 q46) _ (@Tropic.Mag.weak q10 q25 _ q17 w _ (Tropic.spot_intro q10 q25 11 w 27 rfl rfl) q21 _
     (Tropic.spot_intro q10 q25 10 q21 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q105) (Tropic.Step.cmp_z _ _ _ _ q73) (Tropic.Mag.twoMark q10 (Scale.v q2.sharp)))) (@Tropic.checked q10 q25 _ 27 rfl rfl) :);
     (Tropic.Mag.finish _ _ q107 :) :); have q109 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q25 10 q21 27 rfl rfl) q108 :); have q117 := (fun (q115 : Tropic.Good q10 true true w) =>
     have q116 := (Tropic.Step.sign_zero q10 w (@And.left _ _ hw) q115 :); (Tropic.Step.cmp_z _ _ _ _ q73 q116 :) :); have q119 := (fun (q77 : ¬Tropic.Promo q10 true w q15) => have q110 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q10 q25 3 q15 27 rfl rfl) q77 :); have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 10)) q109 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) q110 :); have q114 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Lin.ofGood _ _ _ w _ _ _ q112 q113) _ q111 :); (Tropic.Lin.finish q10 q25 true w true (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.spot_intro q10 q25 11 w 27 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 19)) (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))))) (Tropic.Lin.plus _ _ _ _ _ q104 _ q114) 0
     (@Tropic.checked q10 q25 _ 27 rfl rfl) q117 :) :); have q120 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q119) :); have q121 := (Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q10 q25 11 w 27 rfl rfl) _ _
     (Tropic.spot_intro q10 q25 3 q15 27 rfl rfl) q120 (Tropic.Step.cmp_z _ _ _ _ q73) q93 :); have q125 := (Tropic.Step.cmp_link _ q17 _ _ q120 (Tropic.Step.cmp_z _ _ _ _ q73) :); have q130 := (fun
     (q124 : Tropic.Promo q10 false q15 q14) => have q126 := (Tropic.Step.cmp_link _ q17 _ _ (Tropic.Step.promo_cmp _ _ _ _ q124) q125 :); have q127 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q25 6 q14 27 rfl rfl) _ _
     (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) (@Scale.R.mod q3 q6) q126 (Tropic.Mag.rootMark q10 q11) :); have q128 := (Tropic.Mag.plus _ _ _ _ q127 _ (@Tropic.Mag.plus q10 q25 q11 _ (@Tropic.Mag.weak q10 q25 q11 q17 w _
     (Tropic.spot_intro q10 q25 11 w 27 rfl rfl) q15 _ (Tropic.spot_intro q10 q25 3 q15 27 rfl rfl) q120 (Tropic.Step.cmp_z _ _ _ _ q73) (Tropic.Mag.twoMark q10 q11)) _ (@Tropic.Mag.weak q10 q25 q11 q17 q15 _
     (Tropic.spot_intro q10 q25 3 q15 27 rfl rfl) q14 _ (Tropic.spot_intro q10 q25 6 q14 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q124) q125 (Tropic.Mag.twoMark q10 q11))) :); have q129 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 11 w 27 rfl rfl) q73 q46 _ q128 (@Tropic.checked q10 q25 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q129 :) :); have q131 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q10 q25 6 q14 27 rfl rfl) q130 :); have q132 := (Tropic.Lin.plus _ _ _ _ _ q123 (Tropic.Pack.spot (Nat.pow 27 6)) q131 :); have q137 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q119) :);
     have q139 := (fun (q122 : ¬Tropic.Cmp q10 q17 q15 q24) => have q133 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q25 16 q24 27 rfl rfl) q122 :); have q136 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 16))) q133 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q134 q135) :); (Tropic.Lin.finish q10 q25 true q15 true (Tropic.Pack.spot (Nat.pow 27 3))
     (Tropic.spot_intro q10 q25 3 q15 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 20)) (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))))) (Tropic.Pack.spot
     (Nat.pow 27 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20))))) (Tropic.Lin.plus _ _ _ _ _ q132 _ q136) 0
     (@Tropic.checked q10 q25 _ 27 rfl rfl) q137 :) :); have q140 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q25 3 q15 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 16 q24 27 rfl rfl) (Classical.byContradiction q139) q125 q93 :);
     have q141 := (Tropic.Mag.plus _ _ _ _ q76 _ (Tropic.Mag.plus _ _ _ _ q121 _ q140) :); have q142 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) _ _
     (Tropic.spot_intro q10 q25 11 w 27 rfl rfl) q73 q46 _ q141 (@Tropic.checked q10 q25 _ 27 rfl rfl) :); have q143 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q142 q97) q99 :); (Tropic.Mag.finish _ _ q143 :)
   have q145 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 w) (Classical.byContradiction q144)
   have q146 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q22) (@Iff.refl _) q145
   have q153 := Tropic.Lin.ofZero _ _ true x _ (@Tropic.Lin.rzPlus q10 q25 _ (Tropic.Lin.rzNeg _ _ _ q28) _ (@Tropic.Lin.radd q10 q25 q21 _ (Tropic.spot_intro q10 q25 10 q21 27 rfl rfl) w _ (Tropic.spot_intro q10 q25 11 w 27 rfl rfl) _ _
     (Tropic.spot_intro q10 q25 9 (x + y) 27 rfl rfl) (@Tropic.Op.subRow q10 _ w)))
   have q154 := Tropic.Lin.ofGood _ _ true x false _ _ (Tropic.spot_intro q10 q25 1 y 27 rfl rfl) (@And.left _ _ hy)
   have q155 := Tropic.Lin.plus _ _ _ _ _ q153 (Tropic.Pack.spot (Nat.pow 27 1)) q154
   have q172 := fun (q151 : ¬Tropic.Cmp q10 q11 x q12) => have q160 := (fun (q157 : Tropic.Promo q10 true x q21) => have q158 := (Tropic.Step.cmp_link _ q17 _ _ (Tropic.Step.promo_cmp _ _ _ _ q157) (Tropic.Step.cmp_z _ _ _ _ q151) :);
     have q159 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q25 10 q21 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) d) q158 _ (@Tropic.Mag.plus q10 q25 _ _
     (@Tropic.Mag.strong q10 q25 _ q11 q12 _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) x _ (Tropic.spot_intro q10 q25 8 x 27 rfl rfl) q151 q46) _ (@Tropic.Mag.weak q10 q25 _ q17 x _ (Tropic.spot_intro q10 q25 8 x 27 rfl rfl) q21 _
     (Tropic.spot_intro q10 q25 10 q21 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q157) (Tropic.Step.cmp_z _ _ _ _ q151) (Tropic.Mag.twoMark q10 (Scale.v q2.sharp)))) (@Tropic.checked q10 q25 _ 27 rfl rfl) :);
     (Tropic.Mag.finish _ _ q159 :) :); have q161 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q25 10 q21 27 rfl rfl) q160 :); have q165 := (fun (q163 : Tropic.Good q10 true true x) =>
     have q164 := (Tropic.Step.sign_zero q10 x (@And.left _ _ hx) q163 :); (Tropic.Step.cmp_z _ _ _ _ q151 q164 :) :); have q167 := (fun (q152 : ¬Tropic.Cmp q10 q17 x w) => have q156 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q10 q25 11 w 27 rfl rfl) q152 :); have q162 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) q156 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) q161 :);
     (Tropic.Lin.finish q10 q25 true x true (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.spot_intro q10 q25 8 x 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 11)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))))
     (Tropic.Lin.plus _ _ _ _ _ q155 _ q162) 0 (@Tropic.checked q10 q25 _ 27 rfl rfl) q165 :) :); have q168 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q167) (Tropic.Step.cmp_z _ _ _ _ q151) :);
     have q169 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q25 11 w 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) (Classical.byContradiction q144) q168 (Tropic.Mag.rootMark q10 q11) :);
     have q170 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q25 8 x 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 11 w 27 rfl rfl) (Classical.byContradiction q167) (Tropic.Step.cmp_z _ _ _ _ q151) (Tropic.Mag.twoMark q10 q11) :);
     have q171 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 8 x 27 rfl rfl) q151 q46 _ (Tropic.Mag.plus _ _ _ _ q169 _ q170) (@Tropic.checked q10 q25 _ 27 rfl rfl) :);
     (Tropic.Mag.finish _ _ q171 :)
   have q173 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 x) (Classical.byContradiction q172)
   have q174 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q23) (@Iff.refl _) q173
   have q189 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q28) _ (@Tropic.Lin.rzPlus q10 q25 _ (@Tropic.Lin.radd q10 q25 q21 _ (Tropic.spot_intro q10 q25 10 q21 27 rfl rfl) w _ (Tropic.spot_intro q10 q25 11 w 27 rfl rfl) _ _
     (Tropic.spot_intro q10 q25 9 (x + y) 27 rfl rfl) (@Tropic.Op.subRow q10 _ w)) _ (@Tropic.Lin.radd q10 q25 q22 _ (Tropic.spot_intro q10 q25 12 q22 27 rfl rfl) q18 _ (Tropic.spot_intro q10 q25 2 q18 27 rfl rfl) w _
     (Tropic.spot_intro q10 q25 11 w 27 rfl rfl) (@Tropic.Op.subRow q10 w q18)))
   have q192 := Tropic.Lin.ofGood _ _ true y false _ _ (Tropic.spot_intro q10 q25 8 x 27 rfl rfl) (@And.left _ _ hx)
   have q215 := fun (q1 : ¬q4 = q7) => have q37 := (fun (q35 : Tropic.Good q10 false false q20) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q4 q7) (@Iff.mpr _ _ (@Tropic.Op.eqSub q10 q18 _) q35)) :); have q41 := (fun (q39 : q18 = q40) => q1
     (@Iff.mpr _ _ (@RTrop.eq q3 q4 q7) q39) :); have q42 := (Tropic.Op.impApp _ _ (@Scale.R.gap q3 q4 q7) (Iff.mpr (@Iff.refl _) q41) :); have q44 := (fun (q38 : ¬Tropic.Cmp q10 q11 q12 q20) => @Iff.mp _ (¬¬Grow q11 1 (q18 - q40))
     (@Iff.refl _) q42 (@Iff.mpr _ _ (@Iff.refl _) q38) :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 4 q20 27 rfl rfl) (Classical.byContradiction q44) q46 q65 :);
     have q69 := (fun (q34 : Tropic.Cmp q10 q17 q20 q21) => have q67 := (Tropic.Mag.plus _ _ _ _ q66 _ (@Tropic.Mag.weak q10 q25 _ q17 q20 _ (Tropic.spot_intro q10 q25 4 q20 27 rfl rfl) q21 _
     (Tropic.spot_intro q10 q25 10 q21 27 rfl rfl) q34 q37 (Tropic.Mag.twoMark q10 (Scale.v q2.sharp))) :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q25 10 q21 27 rfl rfl) _ _
     (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) d) (Tropic.Step.cmp_link _ _ _ _ q34 q37) _ q67 (@Tropic.checked q10 q25 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :) :);
     have q70 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q25 10 q21 27 rfl rfl) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ _ q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) q70 :); have q148 := (fun
     (q72 : Tropic.Cmp q10 q17 q20 q22) => have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q25 12 q22 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) q146 (Tropic.Step.cmp_link _ _ _ _ q72 q37) _
     (@Tropic.Mag.plus q10 q25 q11 _ (@Tropic.Mag.weak q10 q25 q11 q11 q12 _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) q20 _ (Tropic.spot_intro q10 q25 4 q20 27 rfl rfl) (Classical.byContradiction q44) q46
     (Tropic.Mag.rootMark q10 q11)) _ (@Tropic.Mag.weak q10 q25 q11 q17 q20 _ (Tropic.spot_intro q10 q25 4 q20 27 rfl rfl) q22 _ (Tropic.spot_intro q10 q25 12 q22 27 rfl rfl) q72 q37 (Tropic.Mag.twoMark q10 q11)))
     (@Tropic.checked q10 q25 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q147 :) :); have q149 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q25 12 q22 27 rfl rfl) q148 :); have q176 := (fun
     (q150 : Tropic.Cmp q10 q17 q20 q23) => have q175 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q25 13 q23 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) q174 (Tropic.Step.cmp_link _ _ _ _ q150 q37) _
     (@Tropic.Mag.plus q10 q25 q11 _ (@Tropic.Mag.weak q10 q25 q11 q11 q12 _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) q20 _ (Tropic.spot_intro q10 q25 4 q20 27 rfl rfl) (Classical.byContradiction q44) q46
     (Tropic.Mag.rootMark q10 q11)) _ (@Tropic.Mag.weak q10 q25 q11 q17 q20 _ (Tropic.spot_intro q10 q25 4 q20 27 rfl rfl) q23 _ (Tropic.spot_intro q10 q25 13 q23 27 rfl rfl) q150 q37 (Tropic.Mag.twoMark q10 q11)))
     (@Tropic.checked q10 q25 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q175 :) :); have q177 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q25 13 q23 27 rfl rfl) q176 :); have q182 := (fun
     (q16 : ¬Tropic.Cmp q10 q17 q20 q15) => have q178 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q25 3 q15 27 rfl rfl) q16 :); have q179 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 13)) q177
     (Tropic.Pack.spot (Nat.pow 27 3)) q178 :); have q180 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) q149 _ q179 :); (Tropic.Lin.finish q10 q25 false q20 false (Tropic.Pack.spot (Nat.pow 27 4))
     (@Tropic.spot_intro q10 _ 4 q20 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot
     (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))))))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 3)))))
     (Tropic.Lin.plus _ _ _ _ _ q71 _ q180) 0 (@Tropic.checked q10 q25 _ 27 rfl rfl) q37 :) :); have q183 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q182) q37 :); have q185 := (fun (q13 : ¬Tropic.Cmp q10 q11 q12 q15) =>
     have q184 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 3 q15 27 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 0 q12 27 rfl rfl) q13 q183 _ (@Tropic.Mag.plus q10 q25 q11 _ (@Tropic.Mag.weak q10 q25 q11 q11 q12 _
     (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) q20 _ (Tropic.spot_intro q10 q25 4 q20 27 rfl rfl) (Classical.byContradiction q44) q46 (Tropic.Mag.rootMark q10 q11)) _ (@Tropic.Mag.weak q10 q25 q11 q17 q20 _
     (Tropic.spot_intro q10 q25 4 q20 27 rfl rfl) q15 _ (Tropic.spot_intro q10 q25 3 q15 27 rfl rfl) (Classical.byContradiction q182) q37 (Tropic.Mag.twoMark q10 q11))) (@Tropic.checked q10 q25 _ 27 rfl rfl) :);
     (Tropic.Mag.finish _ _ q184 :) :); have q187 := (fun (q8 : Tropic.Cmp q10 q11 y q12) => @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q15) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q3 y) q8) (Classical.byContradiction q185) :);
     have q196 := (fun (q193 : Tropic.Promo q10 true y q21) => have q194 := (Tropic.Step.cmp_link _ q17 _ _ (Tropic.Step.promo_cmp _ _ _ _ q193) (Tropic.Step.cmp_z _ _ _ _ q187) :); have q195 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q25 10 q21 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) d) q194 _ (@Tropic.Mag.plus q10 q25 _ _ (@Tropic.Mag.strong q10 q25 _ q11 q12 _
     (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) y _ (Tropic.spot_intro q10 q25 1 y 27 rfl rfl) q187 q46) _ (@Tropic.Mag.weak q10 q25 _ q17 y _ (Tropic.spot_intro q10 q25 1 y 27 rfl rfl) q21 _ (Tropic.spot_intro q10 q25 10 q21 27 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q193) (Tropic.Step.cmp_z _ _ _ _ q187) (Tropic.Mag.twoMark q10 (Scale.v q2.sharp)))) (@Tropic.checked q10 q25 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q195 :) :);
     have q197 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q25 10 q21 27 rfl rfl) q196 :); have q201 := (fun (q198 : Tropic.Promo q10 true y q22) => have q199 := (Tropic.Step.cmp_link _ q17 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q198) (Tropic.Step.cmp_z _ _ _ _ q187) :); have q200 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q25 12 q22 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) q146 q199 _
     (@Tropic.Mag.plus q10 q25 q11 _ (@Tropic.Mag.strong q10 q25 q11 q11 q12 _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl) y _ (Tropic.spot_intro q10 q25 1 y 27 rfl rfl) q187 q46) _ (@Tropic.Mag.weak q10 q25 q11 q17 y _
     (Tropic.spot_intro q10 q25 1 y 27 rfl rfl) q22 _ (Tropic.spot_intro q10 q25 12 q22 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q198) (Tropic.Step.cmp_z _ _ _ _ q187) (Tropic.Mag.twoMark q10 q11)))
     (@Tropic.checked q10 q25 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q200 :) :); have q202 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q25 12 q22 27 rfl rfl) q201 :); have q203 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) q197 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) q202 :); have q204 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 8)) q192 _ q203 :); have q207 := (fun
     (q205 : Tropic.Good q10 true true y) => have q206 := (Tropic.Step.sign_zero q10 y (@And.left _ _ hy) q205 :); (Tropic.Step.cmp_z _ _ _ _ q187 q206 :) :); have q209 := (fun (q188 : ¬Tropic.Promo q10 true y q18) =>
     have q190 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q25 2 q18 27 rfl rfl) q188 :); have q191 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true y _ q189) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 2))) q190 :); (Tropic.Lin.finish q10 q25 true y true (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.spot_intro q10 q25 1 y 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10))
     (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 11)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 12)))))) (Tropic.Lin.plus _ _ _ _ _ q191 _ q204) 0 (@Tropic.checked q10 q25 _ 27 rfl rfl) q207 :) :); have q210 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q209) :);
     have q211 := (Tropic.Step.cmp_link _ q17 _ _ q210 (Tropic.Step.cmp_z _ _ _ _ q187) :); have q212 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q25 2 q18 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 0 q12 27 rfl rfl)
     (@Scale.R.mod q3 q4) q211 (Tropic.Mag.rootMark q10 q11) :); have q213 := (Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q10 q25 1 y 27 rfl rfl) _ _ (Tropic.spot_intro q10 q25 2 q18 27 rfl rfl) q210 (Tropic.Step.cmp_z _ _ _ _ q187)
     (Tropic.Mag.twoMark q10 q11) :); have q214 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 y 27 rfl rfl) q187 q46 _ (Tropic.Mag.plus _ _ _ _ q212 _ q213)
     (@Tropic.checked q10 q25 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q214 :)
   exact Classical.byContradiction q215)

/-- Radix join fills combined width, by dimension. -/
lemma weld (hx : 0 ≤ x ∧ x ≤ z.bar) (hy : 0 ≤ y ∧ y ≤ z.bar)
    (p : 0 < m) (e : z.logSize m =ₐ[z.sharp.v] x)
    (hw : 0 ≤ w ∧ w ≤ z.bar) (d : x + y =ₐ[z.sharp.v] w) :
    z.v x ⊔ (z.v y).image (z.track (z.natMat m)) = z.v w := by
  apply Zone.eq_of_le_of_dim_ge
  · apply sup_le _ (Bound.track hy hw (z.ok_natMat _) (by (set_option backward.isDefEq.respectTransparency false in
                                                           let q2 := z.toParams
                                                           let q3 := q2.toSettings
                                                           let q4 := Scale.v q3.sharp
                                                           let q5 := ht q2 (natMat q2 m)
                                                           let q6 := y + q5
                                                           have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                           let q10 := q6 - w
                                                           let q11 := max q10 0
                                                           let q12 := Tropic.Step.zero q9
                                                           let q13 := Tropic.Op.sub q9 q11 q12
                                                           let q14 := Tropic.Step.one q9
                                                           let q15 := Tropic.Op.sub q9 q5 (hlog (hnatCast m) / hnatCast q3.n)
                                                           let q16 : (Tropic.Basis q9) := { base := 31, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => x + y - w) fun h => q14) (Tropic.fork q9 2
                                                                                              (fun h => q11) fun h => q13)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => y) fun h => q5) (Tropic.fork q9 6 (fun h => q6) fun h => q10)))
                                                                                              (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => w) fun h => Tropic.Op.sub q9 q11 q10) (Tropic.fork q9 10 (fun h => q12) fun h =>
                                                             logSize q2 m - x)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => x) fun h => hlog (hnatCast m) / hnatCast q3.n) (Tropic.fork q9 14 (fun h => x + y) fun h => q15))) }
                                                           have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q16 4 y 31 rfl rfl) _ _ (Tropic.spot_intro q9 q16 5 q5 31 rfl rfl) _ _ (Tropic.spot_intro q9 q16 6 q6 31 rfl rfl) (@Eq.refl
                                                             (NSA.Obj.El (fixed ℝ)) q6)
                                                           have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q16 7 q10 31 rfl rfl) _ _ (Tropic.spot_intro q9 q16 8 w 31 rfl rfl) _ _ (Tropic.spot_intro q9 q16 6 q6 31 rfl rfl)
                                                             (Tropic.Op.subRow q9 q6 w)
                                                           have q19 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzNeg _ _ _ q18)
                                                           have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 9 _ 31 rfl rfl) q10 _ (Tropic.spot_intro q9 q16 7 q10 31 rfl rfl) q11 _
                                                             (@Tropic.spot_intro q9 q16 2 q11 31 rfl rfl) (@Tropic.Op.subRow q9 q11 q10)) _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 q13 _
                                                             (@Tropic.spot_intro q9 q16 3 q13 31 rfl rfl) q12 _ (@Tropic.spot_intro q9 q16 10 q12 31 rfl rfl) q11 _ (@Tropic.spot_intro q9 q16 2 q11 31 rfl rfl)
                                                             (@Tropic.Op.subRow q9 q11 q12)))
                                                           have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 11 _ 31 rfl rfl) x _ (@Tropic.spot_intro q9 q16 12 x 31 rfl rfl) _ _
                                                             (@Tropic.spot_intro q9 q16 13 _ 31 rfl rfl) (@Tropic.Op.subRow q9 _ x)) _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 x _ (@Tropic.spot_intro q9 q16 12 x 31 rfl rfl) y _
                                                             (Tropic.spot_intro q9 q16 4 y 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q16 14 _ 31 rfl rfl) rfl))
                                                           have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzPlus q9 q16 _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 0 _ 31 rfl rfl) w _
                                                             (Tropic.spot_intro q9 q16 8 w 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q16 14 _ 31 rfl rfl) (@Tropic.Op.subRow q9 _ w)) _ (@Tropic.Lin.radd q9 q16 q15 _
                                                             (@Tropic.spot_intro q9 q16 15 q15 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q16 13 _ 31 rfl rfl) q5 _ (Tropic.spot_intro q9 q16 5 q5 31 rfl rfl) (@Tropic.Op.subRow q9 q5 _)))
                                                           have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20) _ q22
                                                           have q24 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q12)
                                                           have q25 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q9 q16 10 q12 31 rfl rfl) q24
                                                           have q27 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 q13 _ (@Tropic.spot_intro q9 q16 3 q13 31 rfl rfl) q12 _
                                                             (Tropic.spot_intro q9 q16 10 q12 31 rfl rfl) q11 _ (Tropic.spot_intro q9 q16 2 q11 31 rfl rfl) (@Tropic.Op.subRow q9 q11 q12)))
                                                           have q28 := Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q9 q16 10 q12 31 rfl rfl) rfl
                                                           have q33 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q3.u) q3.bar q14) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q3))
                                                           have q34 := Tropic.Step.cmp_link q9 (Scale.v q3.r) q3.bar q14 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q33)
                                                           let q46 := Tropic.Step.two q9
                                                           have q52 := Tropic.checked q9 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot
                                                             (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.swap
                                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 2)) 1))) 31 rfl rfl
                                                           have q60 := Tropic.spot_intro q9 q16 0 (x + y - w) 31 rfl rfl
                                                           have q61 := @Iff.mp (q5 ≤ logSize q2 m) (Tropic.Good q9 true true q15) (@Tropic.Op.leSub q9 q5 _) (ht_natMat q2 m)
                                                           have q62 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q9 q16 15 q15 31 rfl rfl) q61
                                                           have q74 := @Iff.mp _ (¬Tropic.Cmp q9 q4 q14 (x + y - w)) (@Iff.refl _) d
                                                           have q76 := Tropic.checked q9 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))))) 31 rfl rfl
                                                           have q78 := fun (q1 : ¬AlmostLE q4 q6 w) => have q32 := (fun (q31 : ¬Tropic.Cmp q9 q4 q14 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q31) :); have q35 := (Tropic.Step.cmp_link _ _ _ _
                                                             (Classical.byContradiction q32) q34 :); have q37 := (fun (q26 : ¬Tropic.Good q9 false false (Tropic.Op.sub q9 q11 q10)) => have q29 := (Tropic.Lin.ofGood _ _ false q11 false _ _
                                                             (Tropic.spot_intro q9 q16 3 q13 31 rfl rfl) (Tropic.Op.maxComp q9 q10 q12 q26) :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) q28 (Tropic.Pack.spot
                                                             (Nat.pow 31 3)) q29 :); (Tropic.Lin.finish q9 q16 false q11 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q9 q16 2 q11 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q30) 0 (@Tropic.checked q9 q16 _ 31 rfl rfl) q35 :) :);
                                                             have q38 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q37) :); have q39 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q9 q16 9 _ 31 rfl rfl) q38 :);
                                                             have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ _
                                                             (Tropic.Lin.ofZero _ _ true q13 _ q23) _ q40 :); have q45 := (fun (q43 : Tropic.Good q9 false false q13) => Tropic.Lin.finish q9 q16 false q11 false (Tropic.Pack.spot
                                                             (Nat.pow 31 2)) (Tropic.spot_intro q9 q16 2 q11 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3))
                                                             (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3))))
                                                             (@Tropic.Lin.plus q9 q16 _ q11 _ q27 _ (@Tropic.Lin.plus q9 q16 _ q11 _ q28 _ (@Tropic.Lin.ofGood q9 q16 _ q11 _ q13 _ (Tropic.spot_intro q9 q16 3 q13 31 rfl rfl) q43))) 0
                                                             (@Tropic.checked q9 q16 _ 31 rfl rfl) q35 :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q16 1 q14 31 rfl rfl) _ _ (Tropic.spot_intro q9 q16 2 q11 31 rfl rfl)
                                                             (Classical.byContradiction q32) q34 (Tropic.Mag.rootMark q9 q4) :); have q54 := (fun (q49 : ¬Tropic.Cmp q9 q46 q11 q13) => have q50 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                             (Tropic.spot_intro q9 q16 3 q13 31 rfl rfl) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) q28 (Tropic.Pack.spot (Nat.pow 31 3)) q50 :);
                                                             (Tropic.Lin.finish q9 q16 false q11 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q9 q16 2 q11 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                             (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q51) 0 q52 q35 :) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _
                                                             (Tropic.spot_intro q9 q16 2 q11 31 rfl rfl) _ _ (Tropic.spot_intro q9 q16 3 q13 31 rfl rfl) (Classical.byContradiction q54) q35 (Tropic.Mag.twoMark q9 q4) :); have q58 := (fun
                                                             (q42 : Tropic.Promo q9 true q13 (logSize q2 m - x)) => have q47 := (Tropic.Step.cmp_link _ q46 _ _ (@Tropic.Step.promo_cmp q9 q13 _ _ q42) q45 :);
                                                             have q56 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q16 q4 q46 q13 _ (Tropic.spot_intro q9 q16 3 q13 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q16 11 _ 31 rfl rfl)
                                                             (@Tropic.Step.promo_cmp q9 q13 _ _ q42) q45 (@Tropic.Mag.twoMark q9 q4)) _ q55 :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 q16 11 _ 31 rfl rfl) _ _
                                                             (Tropic.spot_intro q9 q16 1 q14 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) q47 _ (Tropic.Mag.plus _ _ _ _ q48 _ q56) (@Tropic.checked q9 q16 _ 31 rfl rfl) :);
                                                             (Tropic.Mag.finish _ _ q57 :) :); have q59 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q9 q16 11 _ 31 rfl rfl) q58 :); have q70 := (fun
                                                             (q65 : Tropic.Good q9 true true q13) => have q66 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxY q9 q10 q12) q65 :); have q67 := (Tropic.Lin.ofGood _ _ false q11 false _ _
                                                             (Tropic.spot_intro q9 q16 3 q13 31 rfl rfl) q66 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) q28 (Tropic.Pack.spot (Nat.pow 31 3)) q67 :);
                                                             (Tropic.Lin.finish q9 q16 false q11 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q9 q16 2 q11 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                             (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q68) 0 q52 q35 :) :); have q72 := (fun (q7 : ¬Tropic.Promo q9 true q13 (x + y - w)) =>
                                                             have q63 := (Tropic.Lin.plus q9 q16 true q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q60 q7) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 31 15))) q62 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))) q59 _ q63 :); (Tropic.Lin.finish q9 q16 true q13 true
                                                             (Tropic.Pack.spot (Nat.pow 31 3)) (@Tropic.spot_intro q9 _ 3 q13 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.swap
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))))) (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))))
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 31 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 31 14)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 31 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 31 5))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))))))
                                                             (Tropic.Lin.plus _ _ _ _ _ q41 _ q64) 0 (@Tropic.checked q9 q16 _ 31 rfl rfl) q70 :) :); have q73 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q72) :);
                                                             have q75 := (Tropic.Mag.plus _ _ _ _ q48 _ (@Tropic.Mag.plus q9 q16 q4 _ (@Tropic.Mag.weak q9 q16 q4 q46 q13 _ (Tropic.spot_intro q9 q16 3 q13 31 rfl rfl) _ _ q60 q73 q45
                                                             (Tropic.Mag.twoMark q9 q4)) _ q55) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ (Tropic.spot_intro q9 q16 1 q14 31 rfl rfl) q74
                                                             (Tropic.Step.cmp_link _ q46 _ _ q73 q45) _ q75 q76 :); (Tropic.Mag.finish _ _ q77 :)
                                                           exact Classical.byContradiction q78)))
    intro s a h
    simpa [z.track_one] using (Bound.track hx hw z.ok_one (by (set_option backward.isDefEq.respectTransparency false in
                                                               let q2 := z.toSettings
                                                               let q3 := Scale.v q2.sharp
                                                               let q4 := x + ht z.toParams 1
                                                               have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                               let q8 := q4 - w
                                                               let q9 := max q8 0
                                                               let q10 := Tropic.Step.one q7
                                                               let q11 : (Tropic.Basis q7) := { base := 21, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => x + y - w) (Tropic.fork q7 1 (fun h => q10) fun h => q9))
                                                                                                  (Tropic.fork q7 3 (fun h => x) (Tropic.fork q7 4 (fun h => ht z.toParams 1) fun h => q4))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q8)
                                                                 (Tropic.fork q7 7 (fun h => w) fun h => Tropic.Op.sub q7 q9 q8)) (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => y) fun h => x + y) (Tropic.fork q7 11 (fun h =>
                                                                 Tropic.Op.sub q7 q9 (Tropic.Step.zero q7)) fun h => Tropic.Step.zero q7))) }
                                                               have q12 := Tropic.spot_intro q7 q11 4 (ht z.toParams 1) 21 rfl rfl
                                                               have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q11 3 x 21 rfl rfl) _ _ q12 _ _ (Tropic.spot_intro q7 q11 5 q4 21 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q4)
                                                               have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q11 6 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q11 7 w 21 rfl rfl) _ _ (Tropic.spot_intro q7 q11 5 q4 21 rfl rfl)
                                                                 (Tropic.Op.subRow q7 q4 w)
                                                               have q15 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                               have q16 := Tropic.spot_intro q7 q11 0 (x + y - w) 21 rfl rfl
                                                               have q17 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro q7 q11 7 w 21 rfl rfl) _ _ (Tropic.spot_intro q7 q11 10 (x + y) 21 rfl rfl) (Tropic.Op.subRow q7 (x + y) w)
                                                               have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 x _ (Tropic.spot_intro q7 q11 3 x 21 rfl rfl) y _
                                                                 (@Tropic.spot_intro q7 q11 9 y 21 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 10 _ 21 rfl rfl) rfl)) _ q17
                                                               have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q11 _ _ (@Tropic.spot_intro q7 q11 8 _ 21 rfl rfl) q8 _ (Tropic.spot_intro q7 q11 6 q8 21 rfl rfl) q9 _
                                                                 (@Tropic.spot_intro q7 q11 2 q9 21 rfl rfl) (@Tropic.Op.subRow q7 q9 q8)) _ q18
                                                               have q20 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q19)
                                                               have q21 := Tropic.Step.of_zero q7 (ht z.toParams 1) true (ht_one z.toParams)
                                                               have q22 := Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q12 q21)
                                                               have q24 := Tropic.spot_intro q7 q11 12 (Tropic.Step.zero q7) 21 rfl rfl
                                                               have q25 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q7)
                                                               have q26 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q24 (Tropic.Step.of_zero _ _ true q25)
                                                               have q27 := Tropic.spot_intro q7 q11 11 (Tropic.Op.sub q7 q9 (Tropic.Step.zero q7)) 21 rfl rfl
                                                               have q35 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q2.bar q10) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                                               have q36 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q2.bar q10 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q35)
                                                               have q38 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 _ _ q27 _ _ q24 q9 _ (Tropic.spot_intro q7 q11 2 q9 21 rfl rfl)
                                                                 (@Tropic.Op.subRow q7 q9 _)))
                                                               have q39 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q24 (Tropic.Step.of_zero _ _ false q25)
                                                               have q40 := Tropic.Lin.ofGood _ _ true q9 false _ _ q27 (Tropic.Op.maxY q7 q8 (Tropic.Step.zero q7))
                                                               have q41 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 12)) q39 (Tropic.Pack.spot (Nat.pow 21 11)) q40
                                                               have q43 := fun (q37 : ¬Tropic.Good q7 true false q9) => Tropic.Lin.finish q7 q11 true q9 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q7 q11 2 q9 21 rfl rfl)
                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 11)))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q41) 0
                                                                 (@Tropic.checked q7 q11 _ 21 rfl rfl) q37
                                                               have q51 := Tropic.Lin.ofGood _ _ true q9 false _ _ (Tropic.spot_intro q7 q11 9 y 21 rfl rfl) (@And.left _ _ hy)
                                                               have q59 := @Iff.mp _ (¬Tropic.Cmp q7 q3 q10 (x + y - w)) (@Iff.refl _) d
                                                               have q62 := Tropic.checked q7 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 21 2)))))) 21 rfl rfl
                                                               have q64 := fun (q1 : ¬AlmostLE q3 q4 w) => have q34 := (fun (q33 : ¬Tropic.Cmp q7 q3 q10 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q46 := (fun
                                                                 (q32 : Tropic.Good q7 true true q9) => have q44 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q43) q32 :); (Tropic.Step.cmp_link _ _ _ _
                                                                 (Classical.byContradiction q34) q36 q44 :) :); have q48 := (fun (q23 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q9 q8)) => have q28 := (Tropic.Op.maxComp q7 q8
                                                                 (Tropic.Step.zero q7) q23 :); have q29 := (Tropic.Step.of_zero _ (Tropic.Op.sub q7 q9 (Tropic.Step.zero q7)) true q28 :); have q30 := (Tropic.Lin.plus _ _ _ _
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q27 q29) :);
                                                                 have q31 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q11 _ q9 _ (@Tropic.Lin.radd q7 q11 _ _ (@Tropic.spot_intro q7 q11 11 _ 21 rfl rfl) _ _
                                                                 (@Tropic.spot_intro q7 q11 12 _ 21 rfl rfl) q9 _ (Tropic.spot_intro q7 q11 2 q9 21 rfl rfl) (@Tropic.Op.subRow q7 q9 _))) _ q30 :); (Tropic.Lin.finish q7 q11 true q9 true
                                                                 (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q7 q11 2 q9 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11))
                                                                 (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12)))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))))) q31 0 (@Tropic.checked q7 q11 _ 21 rfl rfl) q46 :) :); have q49 := (Tropic.Step.of_zero _ _ true
                                                                 (Classical.byContradiction q48) :); have q50 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q7 q11 8 _ 21 rfl rfl) q49 :); have q55 := (fun
                                                                 (q5 : ¬Tropic.Promo q7 true q9 (x + y - w)) => have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 9)) q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))
                                                                 (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q16 q5) :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q50 _ q52 :);
                                                                 (Tropic.Lin.finish q7 q11 true q9 true (Tropic.Pack.spot (Nat.pow 21 2)) (@Tropic.spot_intro q7 _ 2 q9 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 21 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 21 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 6)))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3))
                                                                 (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0))
                                                                 (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))))))
                                                                 (Tropic.Lin.plus _ _ _ _ _ q22 _ q53) 0 (@Tropic.checked q7 q11 _ 21 rfl rfl) q46 :) :); have q56 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q55) :);
                                                                 have q57 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q36 :); have q58 := (Tropic.Step.cmp_link _ (Tropic.Step.two q7) _ _ q56 q57 :);
                                                                 have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q11 1 q10 21 rfl rfl) _ _ (Tropic.spot_intro q7 q11 2 q9 21 rfl rfl) (Classical.byContradiction q34) q36
                                                                 (Tropic.Mag.rootMark q7 q3) :); have q61 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q7) _ _ (Tropic.spot_intro q7 q11 2 q9 21 rfl rfl) _ _ q16 q56 q57
                                                                 (Tropic.Mag.twoMark q7 q3) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q7 q11 1 q10 21 rfl rfl) q59 q58 _
                                                                 (Tropic.Mag.plus _ _ _ _ q60 _ q61) q62 :); (Tropic.Mag.finish _ _ q63 :)
                                                               exact Classical.byContradiction q64)))
      (Zone.act_mem_image _ h)
  rw [dim_weld z hx hy hw d]
  exact Bound.split hx hy p e

/-- Radix pair disjoint. -/
lemma apart (hx : 0 ≤ x ∧ x ≤ z.bar) (hy : 0 ≤ y ∧ y ≤ z.bar)
    (p : 0 < m) (e : z.logSize m =ₐ[z.sharp.v] x) :
    z.v x ⊓ (z.v y).image (z.track (z.natMat m)) = ⊥ := by
  rw [← Zone.dim_eq_zero]
  refine le_antisymm ?_ (Zone.dim_nonneg _)
  linarith only [Bound.split hx hy p e, (z.v y).dim_image_le (z.track (z.natMat m)),
    (z.v x).dim_inf_add_sup ((z.v y).image (z.track (z.natMat m)))]

/-- Radix multiplier via stepping. -/
def pad (y : ℝˢ) : ℕˢ := z.q.nat ^ z.step z.q y

omit [Bound z] in
lemma pad_pos (y : ℝˢ) : 0 < pad z y := by
  have h := z.q.nat_pos
  (suffices q0 : ∀ (capture : Nat.Primes), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture.val) → ∀ (x6 : ℝ), ∀ (x7 : ℕ), @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (capture.val ^ ⌈x6 * Nat.cast x7 / Real.log
     (Nat.cast capture.val)⌉₊) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.q
      let q8 := HPrime.nat q4
      let q18 := step z.toParams q4 y
      have q35 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q33 := (fun
        (q2 : ShelfModel.Sample → Nat.Primes) (q3 : Rep q1 q4 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _
        (HPrime.nat._proof_1 q4) _ q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => (q2 i).val) q5 q7 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q9 :); have q32 := (fun
        (q11 : Reidx q1) (q12 : ∀ (i : ShelfModel.Sample), 0 < (q2 (q11.run i)).val) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q11.stage)
        (@Transfer.tr_std q11.stage ℕ 0) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => (q2 (q11.run i)).val) (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
        (HPrime.nat._proof_1 q4) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx q1 _ _ _ q2 q3 q11))) :); have q30 := (fun (q13 : ShelfModel.Sample → ℝ)
        (q14 : Rep q11.stage y q13) => have q28 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q11.stage z.n q15) => have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (step._proof_1 z.toParams q4 y) _
        (@Transfer.Prog.models_push _ _ _ _ _ q4 _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ q15 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ y _ q13 (@Transfer.Prog.models_empty q11.stage) q14) q16)
        (@Rep.reidx q1 _ _ _ q2 q3 q11)) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ (fun i => ⌈q13 i * Nat.cast (q15 i) / Real.log (Nat.cast (q2 (q11.run i)).val)⌉₊) q19 q20 :);
        have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow q8 q18) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (pad z y) _ (fun i => (q2 (q11.run i)).val ^ ⌈q13 i * Nat.cast
        (q15 i) / Real.log (Nat.cast (q2 (q11.run i)).val)⌉₊) q17 q22 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q23 :); have q26 := (fun (q25 : ShelfModel.Sample) => q0 _ (q12 q25) (q13 q25) (q15 q25) :);
        (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q24 q26) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage Type ℕ) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage Type ℝ) q30 :) :);
        (Transfer.dischargeProof _ _ _ h _ q10 q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q33 :)
      exact Transfer.doneClose _ _ q35); clear y h; intro capture h y capture)
  exact pow_pos h _

omit [Bound z] in
lemma pad_size (hy : 0 ≤ y) : z.logSize (pad z y) =ₐ[z.sharp.v] y := by
  rw [pad, z.logSize_power]
  exact z.step_sharp z.q_mem hy

/-- A legally chosen complement (through the full bar). -/
def tail (y : ℝˢ) : z.C.Zone z.w :=
  (z.v (z.bar-y)).image (z.track (z.natMat (pad z y)))

omit [Bound z] in
theorem legal_tail : Legal (tail z) := by unfold tail; exact fun I => plot_fun (α := fun i => NSA.Obj.El (fixed ℝ)) (β := fun i x => Zone (G := z.G) (Chassis.C z.toChassis) (Chassis.w z.toChassis)) fun J r x a => Plot.app (α := fun i =>
                                            (Sig.toKnobs (G := z.G) (Chassis.sigX z.toChassis)).Arr (Chassis.w z.toChassis) (Chassis.w z.toChassis)) (β := fun i x => Zone (G := z.G) (Chassis.C z.toChassis) (Chassis.w z.toChassis))
                                            (f := fun i => Zone.image (Sheets.v z (z.bar - x i))) (Plot.app (α := fun i => Zone (G := z.G) (Chassis.C z.toChassis) (Chassis.w z.toChassis)) (β := fun i x => (Sig.toKnobs (G := z.G)
                                            (Chassis.sigX z.toChassis)).Arr (Chassis.w z.toChassis) (Chassis.w z.toChassis) → Zone (G := z.G) (Chassis.C z.toChassis) (Chassis.w z.toChassis)) (Plot.app (α := fun i => (Sig.toKnobs (G := z.G)
                                            (Chassis.sigX z.toChassis)).Wire) (β := fun i x => Zone (G := z.G) (Chassis.C z.toChassis) (Chassis.w z.toChassis) → (Sig.toKnobs (G := z.G) (Chassis.sigX z.toChassis)).Arr
                                            (Chassis.w z.toChassis) x → Zone (Chassis.C z.toChassis) x) (Plot.app (α := fun i => (Sig.toKnobs (G := z.G) (Chassis.sigX z.toChassis)).Wire) (β := fun i x =>
                                            {B : (Sig.toKnobs (G := z.G) (Chassis.sigX z.toChassis)).Wire} → Zone (Chassis.C z.toChassis) x → (Sig.toKnobs (G := z.G) (Chassis.sigX z.toChassis)).Arr x B → Zone (Chassis.C z.toChassis) B)
                                            (Zone.legal_image J) (x := fun i => Chassis.w z.toChassis) (legal_auto (Chassis.w z.toChassis) J)) (x := fun i => Chassis.w z.toChassis) (legal_auto (Chassis.w z.toChassis) J)) (x := fun i =>
                                            Sheets.v z (z.bar - x i)) (Plot.app (α := fun i => NSA.Obj.El (fixed ℝ)) (β := fun i x => Zone (G := z.G) (Chassis.C z.toChassis) (Chassis.w z.toChassis)) (Sheets.legal_v z J) (x := fun i =>
                                            z.bar - x i) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => HSub.hSub (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto
                                            (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty z.bar) J) ‹Plot (α := fun i => NSA.Obj.El (fixed ℝ)) (S := internalSpace Dyn) x›)))) (x := fun i =>
                                            Chassis.track z.toChassis (natMat z.toParams (pad z (x i)))) (Plot.app (α := fun i => NSA.Obj.El (mat z.toParams)) (β := fun i x => (Sig.toKnobs (G := z.G) (Motor.sigX z.motor)).Arr
  (Motor.w z.motor) (Motor.w z.motor)) (Chassis.legal_track z.toChassis J) (x := fun i => natMat z.toParams (pad z (x i))) (Transfer.Prog.plot_read
  ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × StationField.K ρ.1.1.2) × Matrix ρ.1.1.2 ρ.1.2 (StationField.K ρ.1.1.1.2)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (StationField.K ρ.1.1.1.1.2)) (fun ρ => HSMul.hSMul
  (α := StationField.K ρ.1.1.1.1.2) (β := Matrix ρ.1.1.1.2 ρ.1.1.2 (StationField.K ρ.1.1.1.1.2)) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × StationField.K ρ.1.1.2) (fun ρ =>
  Matrix ρ.1.1.2 ρ.1.2 (StationField.K ρ.1.1.1.2)) (Transfer.Prog.plot_push
  ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => StationField.K ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
    ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) z.L) z.L) J) (Transfer.Prog.plot_read
    ((_ : (_ : PUnit.{1}) × StationField) × ℕ) (fun ρ => StationField.K ρ.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
    (fixed StationField) Transfer.Prog.empty z.k) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => HPow.hPow (α := ℕ) (β := ℕ) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
    (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (HPrime.nat z.q)) J) (Transfer.Prog.plot_read ((_ : (_ : (_ : PUnit.{1}) × ℝ) × ℕ) × Nat.Primes) (fun ρ => ℕ) (fun ρ => ⌈HMul.hMul
    (α := ℝ) ρ.1.1.2 ↑ρ.1.2 / Real.log ↑↑ρ.2⌉₊) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℝ) × ℕ) (fun ρ => Nat.Primes) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
    (legal_auto Transfer.Prog.empty J) ‹Plot (α := fun i => NSA.Obj.El (fixed ℝ)) (S := internalSpace Dyn) x›) (legal_auto z.n J)) (legal_auto z.q J)))))))) (legal_auto 1 J))))

/-- An internal envelope around Pass. -/
def Ready (x y : ℝˢ) (A : z.mat) :=
  (0 ≤ x ∧ x ≤ z.bar) ∧ (0 ≤ y ∧ y ≤ z.bar) ∧ z.OK A ∧ x + z.ht A ≤ z.bar

omit [Bound z] in
lemma ready (h : z.Pass x y A) : Ready z x y A :=
  ⟨by (set_option backward.isDefEq.respectTransparency false in
       let q2 := z.toSettings
       let q3 := q2.bar
       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
       have q6 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q2.G) (Tropic.Step.one q5)) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
       have q7 := Tropic.Step.cmp_link q5 (Scale.v q2.sharp) (Scale.v q2.G) (Tropic.Step.one q5) (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q6)
       have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 x q3) }) 3 (Tropic.Op.sub q5 x q3) 7 rfl rfl
       have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 x q3) }) 1 q3 7 rfl rfl
       have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 x q3) }) 2 x 7 rfl rfl
       have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q5 x q3)
       have q13 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q12)
       have q19 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
       have q20 := @Iff.mp (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q3) q19
       have q23 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q3 (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
       have q25 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 x q3) }) 0 (Tropic.Step.one q5) 7 rfl rfl
       have q29 := fun (q1 : ¬(0 ≤ x ∧ x ≤ q3)) => have q16 := (fun (q14 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 x q3)) => q1 (@And.intro _ _ (@And.left _ _ (Pass.left h)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 x q3)
         (@Tropic.Step.sign_cover q5 _ q14))) :); have q17 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q9 (Classical.byContradiction q16) :); have q22 := (fun (q8 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q3 x) => have q18 := (Tropic.Lin.plus _ _ _ _
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q8) (Tropic.Pack.spot (Nat.pow 7 3)) q17 :); (Tropic.Lin.finish q5
         ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 x q3) }) true q3 true (Tropic.Pack.spot (Nat.pow 7 1))
         (@Tropic.spot_intro q5 _ 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q18) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q20 :) :);
         have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q25 (And.right (Pass.left h)) q24 (Tropic.Mag.rootMark q5 (Scale.v
         (d z.toParams))) :); have q27 := (Tropic.Mag.plus _ _ _ _ q26 _ (@Tropic.Mag.weak q5 _ _ _ q3 _ q10 x _ q11 (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) (@Tropic.Mag.twoMark q5 _)) :);
         have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d _))) q7 _ q27
         (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q28 :)
       exact Classical.byContradiction q29),by (set_option backward.isDefEq.respectTransparency false in
                                                let q2 := z.toSettings
                                                let q3 := q2.bar
                                                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                have q6 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q2.G) (Tropic.Step.one q5)) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                                                have q7 := Tropic.Step.cmp_link q5 (Scale.v q2.sharp) (Scale.v q2.G) (Tropic.Step.one q5) (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => y) fun h =>
                                                  Tropic.Op.sub q5 y q3) }) 3 (Tropic.Op.sub q5 y q3) 7 rfl rfl
                                                have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => y) fun h =>
                                                  Tropic.Op.sub q5 y q3) }) 1 q3 7 rfl rfl
                                                have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => y) fun h =>
                                                  Tropic.Op.sub q5 y q3) }) 2 y 7 rfl rfl
                                                have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q5 y q3)
                                                have q13 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                                have q19 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                have q20 := @Iff.mp (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q3) q19
                                                have q23 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q3 (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                                have q25 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => y) fun h =>
                                                  Tropic.Op.sub q5 y q3) }) 0 (Tropic.Step.one q5) 7 rfl rfl
                                                have q29 := fun (q1 : ¬(0 ≤ y ∧ y ≤ q3)) => have q16 := (fun (q14 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 y q3)) => q1 (@And.intro _ _ (@And.left _ _ (Pass.right h)) (@Iff.mpr _ _
                                                  (@Tropic.Op.leSub q5 y q3) (@Tropic.Step.sign_cover q5 _ q14))) :); have q17 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q9 (Classical.byContradiction q16) :); have q22 := (fun (q8 : ¬Tropic.Cmp q5
                                                  (Tropic.Step.two q5) q3 y) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q8) (Tropic.Pack.spot
                                                  (Nat.pow 7 3)) q17 :); (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q3) (Tropic.fork q5 2 (fun h => y) fun h =>
                                                  Tropic.Op.sub q5 y q3) }) true q3 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                                  (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q18) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q20 :) :); have q24 := (Tropic.Step.cmp_link _ _ _ _
                                                  (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q25 (And.right (Pass.right h)) q24 (Tropic.Mag.rootMark q5 (Scale.v
                                                  (d z.toParams))) :); have q27 := (Tropic.Mag.plus _ _ _ _ q26 _ (@Tropic.Mag.weak q5 _ _ _ q3 _ q10 y _ q11 (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23)
                                                  (@Tropic.Mag.twoMark q5 _)) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                  (@And.right _ _ (@gaps_d _))) q7 _ q27 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q28 :)
                                                exact Classical.byContradiction q29),h.ok,by (set_option backward.isDefEq.respectTransparency false in
                                                                                              let q2 := z.toParams
                                                                                              let q3 := x + ht q2 A
                                                                                              let q4 := q2.toSettings
                                                                                              let q5 := q4.bar
                                                                                              have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                              let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                                              let q9 := q3 - y
                                                                                              let q10 := max q9 0
                                                                                              let q11 := Tropic.Step.one q8
                                                                                              let q12 := Tropic.Op.sub q8 q3 q5
                                                                                              let q13 : (Tropic.Basis q8) := { base := 15, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q11)
                                                                                                                                 (Tropic.fork q8 2 (fun h => q5) fun h => q12)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q3) fun h => q9)
                                                                                                (Tropic.fork q8 6 (fun h => y) fun h => Tropic.Op.sub q8 q10 q9)) }
                                                                                              have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q13 5 q9 15 rfl rfl) _ _ (Tropic.spot_intro q8 q13 6 y 15 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q8 q13 4 q3 15 rfl rfl) (Tropic.Op.subRow q8 q3 y)
                                                                                              have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q8 q13 _ _ (@Tropic.spot_intro q8 q13 7 _ 15 rfl rfl) q9 _
                                                                                                (Tropic.spot_intro q8 q13 5 q9 15 rfl rfl) q10 _ (@Tropic.spot_intro q8 q13 0 q10 15 rfl rfl) (@Tropic.Op.subRow q8 q10 q9))
                                                                                              have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 _ _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 3 _ 15 rfl rfl) q5 _
                                                                                                (@Tropic.spot_intro q8 _ 2 q5 15 rfl rfl) q3 _ (@Tropic.spot_intro q8 _ 4 q3 15 rfl rfl) (@Tropic.Op.subRow q8 q3 q5))) _
                                                                                                (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
                                                                                              let q23 := Tropic.Step.two q8
                                                                                              let q24 := Scale.v q4.G
                                                                                              have q25 := @Iff.mp _ (¬Tropic.Cmp q8 q23 q24 q11) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q4))
                                                                                              let q26 := Scale.v q4.sharp
                                                                                              have q27 := Tropic.Step.cmp_link q8 q26 q24 q11 (@And.right _ _ (@And.right _ _ (@Settings.on_G q4))) (Tropic.Step.cmp_z _ _ _ _ q25)
                                                                                              have q28 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q4.u) q5 q11) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q4))
                                                                                              have q32 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v (d q2)) q5 q11) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
                                                                                              have q33 := Tropic.checked q8 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))
                                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
                                                                                              have q35 := fun (q22 : Tropic.Cmp q8 q23 q5 y) => have q29 := (Tropic.Step.cmp_link _ _ _ _ q22 (Tropic.Step.cmp_z _ _ _ _ q28) :);
                                                                                                have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q13 6 y 15 rfl rfl) _ _ (Tropic.spot_intro q8 q13 1 q11 15 rfl rfl) (And.right
                                                                                                (Pass.right h)) q29 (Tropic.Mag.rootMark q8 (Scale.v (d q2))) :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                (Tropic.spot_intro q8 q13 2 q5 15 rfl rfl) _ _ (Tropic.spot_intro q8 q13 6 y 15 rfl rfl) q22 (Tropic.Step.cmp_z _ _ _ _ q28)
                                                                                                (Tropic.Mag.twoMark q8 (Scale.v (d q2))) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q13 1 q11 15 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q8 q13 2 q5 15 rfl rfl) q32 q27 _ (Tropic.Mag.plus _ _ _ _ q30 _ q31) q33 :); (Tropic.Mag.finish _ _ q34 :)
                                                                                              have q36 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q13 6 y 15 rfl rfl) q35
                                                                                              let q38 := Tropic.Step.zero q8
                                                                                              have q39 := Tropic.spot_intro q8 q13 7 (Tropic.Op.sub q8 q10 q9) 15 rfl rfl
                                                                                              have q40 := Tropic.Lin.ofGood _ _ true q5 false _ _ q39 (Tropic.Op.maxX q8 q9 q38)
                                                                                              have q43 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q4)))
                                                                                              have q44 := @Iff.mp (0 < q5) (¬Tropic.Good q8 true true q5) (Tropic.Op.ltNot q8 q38 q5) q43
                                                                                              have q49 := @Iff.mp _ (¬Tropic.Cmp q8 q26 q11 q10) (@Iff.refl _) (Pass.covers h)
                                                                                              have q50 := Tropic.Mag.strong _ _ q26 _ _ _ (Tropic.spot_intro q8 q13 1 q11 15 rfl rfl) _ _ (Tropic.spot_intro q8 q13 2 q5 15 rfl rfl) q32 q27
                                                                                              have q52 := Tropic.checked q8 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))
                                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
                                                                                              have q54 := fun (q1 : ¬q3 ≤ q5) => have q19 := (fun (q17 : ¬Tropic.Good q8 true false q12) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q3 q5)
                                                                                                (@Tropic.Step.sign_cover q8 q12 q17)) :); have q20 := (Tropic.Lin.ofGood q8 q13 true q5 false q12 (Tropic.Pack.spot (Nat.pow 15 3))
                                                                                                (Tropic.spot_intro q8 q13 3 q12 15 rfl rfl) (Classical.byContradiction q19) :); have q21 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                (Tropic.Lin.ofZero _ _ true q5 _ q16) (Tropic.Pack.spot (Nat.pow 15 3)) q20 :); have q46 := (fun (q6 : ¬Tropic.Promo q8 true q5 q10) =>
                                                                                                have q37 := (Tropic.Lin.ofNotPromo q8 q13 q5 true q10 (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q8 q13 0 q10 15 rfl rfl) q6 :);
                                                                                                have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q37 (Tropic.Pack.spot (Nat.pow 15 7)) q40 :);
                                                                                                have q42 := (Tropic.Lin.plus q8 q13 true q5 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q36 (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.spot (Nat.pow 15 7))) q41 :); (Tropic.Lin.finish q8 q13 true q5 true (Tropic.Pack.spot
                                                                                                (Nat.pow 15 2)) (@Tropic.spot_intro q8 _ 2 q5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6)))
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7))
                                                                                                (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))))) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.spot
                                                                                                (Nat.pow 15 7))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q42) 0 (@Tropic.checked q8 q13 _ 15 rfl rfl) q44 :) :);
                                                                                                have q47 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q46) :); have q48 := (Tropic.Step.cmp_link _ q23 _ _ q47
                                                                                                (Tropic.Step.cmp_z _ _ _ _ q28) :); have q51 := (Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q8 q13 2 q5 15 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q8 q13 0 q10 15 rfl rfl) q47 (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.twoMark q8 q26) :);
                                                                                                have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q13 0 q10 15 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q8 q13 1 q11 15 rfl rfl) q49 q48 _ (Tropic.Mag.plus _ _ _ _ q50 _ q51) q52 :); (Tropic.Mag.finish _ _ q53 :)
                                                                                              exact Classical.byContradiction q54)⟩

/-- On internal envelope can trim track image to target along known complementary tail. -/
lemma reserve (h : Ready z x y A) :
    z.v y ⊓ tail z y = ⊥ ∧ (z.v x).image (z.track A) ≤ z.v y ⊔ tail z y := by
  obtain ⟨hx,hy,k,n⟩ := h
  have hy' : 0 ≤ z.bar-y ∧ z.bar-y ≤ z.bar := by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 := z.bar
                                                  let q3 := q2 - y
                                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                  let q6 := Tropic.Op.sub q5 q3 q2
                                                  let q7 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q3) fun h => y) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => q6) fun h =>
                                                    Tropic.Op.sub q5 y q2)) }
                                                  have q8 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q7 0 q3 9 rfl rfl) _ _ (Tropic.spot_intro q5 q7 1 y 9 rfl rfl) _ _ (Tropic.spot_intro q5 q7 2 q2 9 rfl rfl)
                                                    (Tropic.Op.subRow q5 q2 y)
                                                  have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q7 3 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q7 2 q2 9 rfl rfl) _ _ (Tropic.spot_intro q5 q7 0 q3 9 rfl rfl)
                                                    (Tropic.Op.subRow q5 q3 q2)
                                                  have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ (Tropic.Lin.rzNeg _ _ _ q9)
                                                  have q11 := Tropic.Lin.ofGood _ _ true q6 false _ _ (Tropic.spot_intro q5 q7 1 y 9 rfl rfl) (@And.left _ _ hy)
                                                  have q12 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q10) (Tropic.Pack.spot (Nat.pow 9 1)) q11
                                                  have q15 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.rzPlus q5 q7 _ q8 _ (@Tropic.Lin.radd q5 q7 _ _ (@Tropic.spot_intro q5 q7 4 _ 9 rfl rfl) q2 _
                                                    (Tropic.spot_intro q5 q7 2 q2 9 rfl rfl) y _ (Tropic.spot_intro q5 q7 1 y 9 rfl rfl) (@Tropic.Op.subRow q5 y q2)))
                                                  have q16 := Tropic.spot_intro q5 q7 4 (Tropic.Op.sub q5 y q2) 9 rfl rfl
                                                  have q17 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 y q2)) (Tropic.Op.leSub q5 y q2) (@And.right _ _ hy)
                                                  have q18 := Tropic.Lin.plus _ _ _ _ _ q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q16 q17)
                                                  have q20 := fun (q14 : ¬Tropic.Good q5 true false q3) => Tropic.Lin.finish q5 q7 true q3 false (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.spot_intro q5 q7 0 q3 9 rfl rfl) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 9 4)))) q18 0 (@Tropic.checked q5 q7 _ 9 rfl rfl) q14
                                                  have q24 := fun (q1 : ¬(0 ≤ q3 ∧ q3 ≤ q2)) => have q22 := (fun (q13 : Tropic.Good q5 true true q6) => have q21 := (@And.intro (0 ≤ q3) _ (Classical.byContradiction q20) (@Iff.mpr _ _
                                                    (@Tropic.Op.leSub q5 q3 q2) q13) :); (q1 q21 :) :); (Tropic.Lin.finish q5 q7 true q6 true (Tropic.Pack.spot (Nat.pow 9 3)) (@Tropic.spot_intro _ _ 3 _ 9 rfl rfl) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot
                                                                                                           (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))))
                                                                                                           (Tropic.Pack.spot (Nat.pow 9 1))) q12 0 (@Tropic.checked q5 q7 _ 9 rfl rfl) q22 :)
                                                  exact Classical.byContradiction q24)
  have b : 0 ≤ z.bar ∧ z.bar ≤ z.bar := by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := z.bar
                                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                            let q5 := Tropic.Op.sub q4 q2 q2
                                            have q6 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => q5) fun h => q2 }) 0 q5 5 rfl rfl
                                            have q7 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => q5) fun h => q2 }) 1 q2 5 rfl rfl
                                            have q8 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q7 (Tropic.Op.subRow q4 q2 q2)
                                            have q9 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzNeg _ _ _ q8)
                                            have q12 := And.right (And.right (Settings.gaps z.toSettings))
                                            have q14 := fun (q11 : ¬Tropic.Good q4 true false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (And.left q12)
                                              (Tropic.Step.sign_cover _ _ q11)
                                            have q18 := fun (q1 : ¬(0 ≤ q2 ∧ q2 ≤ q2)) => have q16 := (fun (q10 : Tropic.Good q4 true true q5) => have q15 := (@And.intro (0 ≤ q2) _ (Classical.byContradiction q14) (@Iff.mpr _ _
                                              (@Tropic.Op.leSub q4 q2 q2) q10) :); (q1 q15 :) :); (Tropic.Lin.finish q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => q5) fun h => q2 }) true q5 true (Tropic.Pack.spot (Nat.pow 5 0))
                                                                                                     (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0))
                                                                                                     (Tropic.Pack.spot (Nat.pow 5 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) q9 0 (@Tropic.checked q4 _ _ 5 rfl rfl) q16 :)
                                            exact Classical.byContradiction q18)
  refine ⟨apart z hy hy' (pad_pos z y) (pad_size z hy.1), ?_⟩
  rw [tail,weld z hy hy' (pad_pos z y) (pad_size z hy.1) b (by (set_option backward.isDefEq.respectTransparency false in
                                                                let q2 := z.toSettings
                                                                let q3 := Scale.v q2.sharp
                                                                let q4 := q2.bar
                                                                let q5 := y + (q4 - y)
                                                                have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                let q8 := q5 - q4
                                                                have q9 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q4 - y) fun h => y) (Tropic.fork q7 2 (fun h => q4) (Tropic.fork q7 3
                                                                  (fun h => q5) fun h => q8)) }) 1 y 11 rfl rfl
                                                                have q10 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q4 - y) fun h => y) (Tropic.fork q7 2 (fun h => q4) (Tropic.fork q7 3
                                                                  (fun h => q5) fun h => q8)) }) 0 (q4 - y) 11 rfl rfl
                                                                have q11 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q4 - y) fun h => y) (Tropic.fork q7 2 (fun h => q4) (Tropic.fork q7 3
                                                                  (fun h => q5) fun h => q8)) }) 3 q5 11 rfl rfl
                                                                have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q5)
                                                                have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 _ q8 _ (@Tropic.spot_intro q7 _ 4 q8 11 rfl rfl) q4 _ (@Tropic.spot_intro q7 _ 2 q4 11 rfl rfl) q5 _ q11
                                                                  (@Tropic.Op.subRow q7 q5 q4))
                                                                have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 _ _ _ q10 y _ q9 q4 _ (@Tropic.spot_intro q7 _ 2 q4 11 rfl rfl) (@Tropic.Op.subRow q7 q4 y))
                                                                have q15 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
                                                                let q17 := Tropic.Step.one q7
                                                                have q19 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q4 q17) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                                                have q20 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q4 q17 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q19)
                                                                have q23 := fun (q1 : ¬AlmostEq q3 q5 q4) => have q18 := (fun (q16 : ¬Tropic.Cmp q7 q3 q17 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q16) :);
                                                                  have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q20 :);
                                                                  (Tropic.Lin.finish q7 ({ base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q4 - y) fun h => y) (Tropic.fork q7 2 (fun h => q4) (Tropic.fork q7 3 (fun h => q5)
                                                                     fun h => q8)) }) false q8 true (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.spot_intro _ _ 4 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))
                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 11 3))))))) (Tropic.Lin.ofZero _ _ false q8 _ q15) 0 (@Tropic.checked q7 _ _ 11 rfl rfl) q21 :)
                                                                exact Classical.byContradiction q23))]
  exact Bound.track hx b k (.of_le n)
