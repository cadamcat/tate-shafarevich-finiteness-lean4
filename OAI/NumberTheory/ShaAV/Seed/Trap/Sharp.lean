-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.Mist.Absolute

/-!
# Robust Bertini gives quantitative separation

Here we give the local estimate, free-standing. We have a system of sections on `X` endowed
with a distance and fiber norms, and assume it admits a cover by disks of radius `r` with
good Taylor estimates (in any direction) and bounded distortion. We axiomatize just the
needed properties of these disks — not keeping track of parametrizations — in
`TaylorCover`. Directions are represented directly by linear functionals giving derivative
in some local trivialization extending the frame at the center of the disk.

Suppose also we have a distinguished family within the unit ball of sections that separates
values quantitatively, at least locally. (This comes from a Segre map in our application.)
Let `h` be a tuple of unit ball sections with a robust Bertini property for perturbation by
the distinguished family: even after adding any two members with coefficients of norm
strictly less than one, there is no point and direction in which *both* value and derivative
of the tuple vanish.

We show (`TaylorCover.sharp`) that `h` is quantitatively transverse: in any direction at
least a value or derivative has a definite lower bound in norm. This persists under small
perturbations in the sup norm, still in our section space but not necessarily using just
the distinguished family. In particular any such perturbation has isolated zeros with a
uniform radius; in fact for two points close enough, their distance times an
explicit constant is a lower bound on the maximum of the two tuple norms.
-/

noncomputable section

@[expose] public section

namespace SAV.Trap

open OAI.NumberTheory.RankCircuits

variable {X K I J : Type*} [Field K] (v : AbsoluteValue K ℝ)
variable (W : X → ℝ) (S : Submodule K (X → K)) (d : X → X → ℝ)
  (test : X → Set ((X → K) →ₗ[K] K)) (r : ℝ)

/-- Along a direction at `x`, represented by a linear functional `L`, there is another
point `y` at distance comparable to `v t` with a Taylor estimate for any section in the unit
ball. -/
structure Step (x : X) (L : (X → K) →ₗ[K] K) (y : X) (t c : K) : Prop where
  lower : v t * r ≤ d x y
  upper : d x y * r ≤ v t
  weight : v c * W x = W y
  error : ∀ f ∈ S, (∀ x, v (f x) * W x ≤ 1) →
    v (c * f y - f x - t * L f) * W x ≤ (v t / r) ^ 2

/-- Disk cover with uniformly good Taylor estimates. -/
structure TaylorCover : Prop where
  pos : 0 < r
  small : r < 1
  weight_pos : ∀ x, 0 < W x
  first : ∀ x, ∀ L ∈ test x, ∀ f ∈ S, ∀ B, 0 < B → (∀ x, v (f x) * W x ≤ B) →
    v (L f) * W x ≤ B / r
  trial : ∀ x, ∀ L ∈ test x,
    ∃ y t c, 0 < v t ∧ v t < r ^ 4 ∧ Step v W S d r x L y t c
  cover : ∀ x y, 0 < d x y → d x y < r ^ 2 →
    ∃ L ∈ test x, ∃ t c, Step v W S d r x L y t c

/-- No test (think: directional derivative) simultaneously kills the whole tuple
at a point where also all values are zero. -/
def Clear (h : J → X → K) : Prop :=
  ∀ x, ∀ L ∈ test x, (∀ j, h j x = 0) → (∀ j, L (h j) = 0) → False

/-- Quantitative separation: near any point, there cannot be two approximate zeros with
precision finer than the distance scale times a fixed factor. -/
def Separates (h : J → X → K) : Prop :=
  ∀ x y, 0 < d x y → d x y ≤ r →
    ∃ j, r * d x y ≤ max (v (h j x) * W x) (v (h j y) * W y)

/-- Family separating nearby points well projectively. -/
structure Wide (g : I → X → K) : Prop where
  mem : ∀ i, g i ∈ S
  bound : ∀ i x, v (g i x) * W x ≤ 1
  wedge : ∀ x y, 0 < d x y → d x y < r →
    ∃ i j, r * d x y ≤ v (g i x * g j y - g j x * g i y) * W x * W y

/-- Bertini property, robust under perturbation by two members of the family. -/
def Robust (g : I → X → K) (h : J → X → K) : Prop :=
  ∀ i k (a b : J → K), (∀ j, v (a j) < 1) → (∀ j, v (b j) < 1) →
    Clear test (fun j => h j + a j • g i + b j • g k)

namespace TaylorCover

variable {v W S d test r} [Mist.Ultra v]
  (cov : TaylorCover v W S d test r)
  {g : I → X → K} (wide : Wide v W S d r g)
  {h : J → X → K} (robust : Robust v test g h)

include cov wide

set_option maxHeartbeats 4000000 in
private lemma minor (x : X) (L : (X → K) →ₗ[K] K) (hL : L ∈ test x) :
    ∃ i k, r ^ 2 ≤ v (g i x * L (g k) - g k x * L (g i)) * W x ^ 2 := by
  have hr := cov.pos
  have hs := cov.small
  have wx := cov.weight_pos x
  obtain ⟨y, t, c, ht, ht', step⟩ := cov.trial x L hL
  obtain ⟨i, k, hik⟩ := wide.wedge x y (by (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1 _
                                            have q2 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (d x y)
                                            let q5 := DFunLike.coe v t
                                            have q6 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q5
                                            have q8 := fun (q4 : Tropic.Good Mist.kit false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good Mist.kit true true q5) q6 ht (Tropic.Step.of_zero Mist.kit q5 true q4)
                                            have q11 := Tropic.Op.ltNot Mist.kit q5 (Tropic.Op.pow Mist.kit r 4)
                                            have q12 := Tropic.Op.leSub Mist.kit (Tropic.Op.pow Mist.kit r 4) q5
                                            have q14 := fun (q10 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Op.pow Mist.kit r 4) q5)) => have q13 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit
                                              (Tropic.Op.pow Mist.kit r 4) q5)) q12 q10 :); (Iff.mp q11 ht' q13 :)
                                            have q15 := Tropic.Step.pow_zero_link Mist.kit r (Tropic.Op.pow Mist.kit r 4) 3 rfl
                                            have q18 := fun (q9 : Tropic.Good Mist.kit false false r) => have q16 := (@Iff.mpr (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit r 4)) (Tropic.Good Mist.kit false false r) q15 q9 :);
                                              (Mist.Rule.bridge_pn (Tropic.Op.pow Mist.kit r 4) q5 false q14 (@And.left _ _ (@Mist.Abs.basic K _ v t)) (Tropic.Step.of_zero _ _ true q16) :)
                                            have q20 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) r
                                            have q22 := fun (q19 : ¬Tropic.Good Mist.kit true false r) => @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q20 hr (Tropic.Step.sign_cover _ _ q19)
                                            have q23 := Tropic.Step.prod_sign Mist.kit q5 r (Tropic.Op.mul Mist.kit q5 r) (@Eq.refl ℝ (Tropic.Op.mul Mist.kit q5 r)) false false (And.left (@Mist.Abs.basic K qi1 v t))
                                              (Classical.byContradiction q22)
                                            have q26 := fun (q3 : Tropic.Good Mist.kit true true (d x y)) => have q24 := (Mist.Rule.bridge_nn (Tropic.Op.mul Mist.kit q5 r) (d x y) true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ _)
                                              (@Step.lower X K _ v W S d r x L y t c step)) q3 :); (Tropic.Step.prod_nz Mist.kit q5 r (Tropic.Op.mul Mist.kit q5 r) (@Eq.refl ℝ (Tropic.Op.mul Mist.kit q5 r)) q8 q18
                                                                                                      (Tropic.Step.sign_zero _ _ q23 q24) :)
                                            have q27 := @Iff.mpr (0 < d x y) (¬Tropic.Good Mist.kit true true (d x y)) q2 q26
                                            exact Classical.byContradiction (fun (q1 : ¬0 < d x y) => q1 q27))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                     rename_i qi1 _
                                                                                                                     let q2 := Tropic.Op.add Mist.kit (Real.log (d x y)) (Real.log r)
                                                                                                                     let q3 := Tropic.Op.mul Mist.kit (d x y) r
                                                                                                                     let q4 := Real.log q3
                                                                                                                     let q5 := Tropic.Op.sub Mist.kit q2 q4
                                                                                                                     let q6 := DFunLike.coe v t
                                                                                                                     let q7 := Real.log q6
                                                                                                                     let q8 := Tropic.Step.one Mist.kit
                                                                                                                     let q9 := Tropic.Op.sub Mist.kit (Real.log q8) (Real.log r)
                                                                                                                     let q10 := Tropic.Op.pow Mist.kit r 4
                                                                                                                     let q11 : (Tropic.Basis Mist.kit) := { base := 35, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log r) (Real.log (d x y))) (Tropic.fork Mist.kit 1 (fun h => Real.log (d x y)) fun h => Real.log r)) (Tropic.fork Mist.kit 3 (fun h => q2) (Tropic.fork Mist.kit 4 (fun h => q5) fun h => q4))) (Tropic.fork Mist.kit 8
                                                                                                                       (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit q4 q7) (Tropic.fork Mist.kit 7 (fun h => q7) fun h => q9))
                                                                                                                       (Tropic.fork Mist.kit 9 (fun h => Real.log q8) (Tropic.fork Mist.kit 10 (fun h => Real.log q10) fun h =>
                                                                                                                       Tropic.Op.sub Mist.kit (Real.log q10) q7))) }
                                                                                                                     have q12 := Tropic.spot_intro Mist.kit q11 1 (Real.log (d x y)) 35 rfl rfl
                                                                                                                     have q13 := Tropic.spot_intro Mist.kit q11 2 (Real.log r) 35 rfl rfl
                                                                                                                     have q14 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ (Tropic.spot_intro Mist.kit q11 3 q2 35 rfl rfl) (@Eq.refl ℝ q2)
                                                                                                                     have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q11 4 q5 35 rfl rfl) _ _
                                                                                                                       (Tropic.spot_intro Mist.kit q11 5 q4 35 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q11 3 q2 35 rfl rfl)
                                                                                                                       (Tropic.Op.subRow Mist.kit q2 q4)
                                                                                                                     have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
                                                                                                                     have q17 := Tropic.spot_intro Mist.kit q11 0 (Tropic.Op.sub Mist.kit (Real.log r) (Real.log (d x y))) 35 rfl rfl
                                                                                                                     have q18 := Tropic.Op.subRow Mist.kit (Real.log r) (Real.log (d x y))
                                                                                                                     have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q12 _ _ q13 q18) _ q16
                                                                                                                     have q20 := Tropic.spot_intro Mist.kit q11 9 (Real.log q8) 35 rfl rfl
                                                                                                                     have q21 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log r)
                                                                                                                     have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q11 8 q9 35 rfl rfl) _ _ q13 _ _ q20 q21
                                                                                                                     have q23 := Tropic.Lin.rzNeg Mist.kit q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8))
                                                                                                                       (Tropic.Pack.spot (Nat.pow 35 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))) q22
                                                                                                                     have q24 := Tropic.spot_intro Mist.kit q11 6 (Tropic.Op.sub Mist.kit q4 q7) 35 rfl rfl
                                                                                                                     have q25 := Tropic.Lin.radd _ _ _ _ q24 _ _ (Tropic.spot_intro Mist.kit q11 7 q7 35 rfl rfl) _ _
                                                                                                                       (Tropic.spot_intro Mist.kit q11 5 q4 35 rfl rfl) (Tropic.Op.subRow Mist.kit q4 q7)
                                                                                                                     have q26 := Tropic.Lin.rzPlus _ _ _ q25 _ (Tropic.Lin.rzTimes _ _ _ q23 2)
                                                                                                                     have q27 := Tropic.spot_intro Mist.kit q11 10 (Real.log q10) 35 rfl rfl
                                                                                                                     have q28 := Tropic.Lin.rscale _ _ _ _ q27 _ _ q13 _ _ (Mist.Rule.log_pow r 4)
                                                                                                                     have q29 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q11 11 _ 35 rfl rfl) _ _
                                                                                                                       (Tropic.spot_intro Mist.kit q11 7 q7 35 rfl rfl) _ _ q27 (Tropic.Op.subRow Mist.kit (Real.log q10) q7)
                                                                                                                     have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q28) _ (Tropic.Lin.rzNeg _ _ _ q29)
                                                                                                                     have q31 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q30)
                                                                                                                     have q36 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) r
                                                                                                                     have q37 := @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q36 hr
                                                                                                                     have q46 := fun (q44 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q6)) => Iff.mp
                                                                                                                       (Tropic.Op.ltNot Mist.kit q6 q10) ht' (@Iff.mpr _ _ (@Tropic.Op.leSub _ q10 q6) q44)
                                                                                                                     have q49 := fun (q43 : Tropic.Good Mist.kit false false r) => have q47 := (@Iff.mpr (Tropic.Good Mist.kit false false q10)
                                                                                                                       (Tropic.Good Mist.kit false false r) (Tropic.Step.pow_zero_link Mist.kit r q10 3 rfl) q43 :);
                                                                                                                       (Mist.Rule.bridge_pn q10 q6 false q46 (@And.left _ _ (@Mist.Abs.basic K _ v t)) (Tropic.Step.of_zero _ _ true q47) :)
                                                                                                                     have q62 := fun (q60 : ¬Tropic.Good Mist.kit true false r) => @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q36 hr
                                                                                                                       (Tropic.Step.sign_cover _ _ q60)
                                                                                                                     have q67 := Tropic.Step.of_zero Mist.kit (Real.log q8) true Real.log_one
                                                                                                                     have q68 := Tropic.Lin.ofGood Mist.kit q11 true q9 true (Real.log q8) (Tropic.Pack.spot (Nat.pow 35 9)) q20 q67
                                                                                                                     have q69 := Tropic.Lin.times Mist.kit q11 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) q68 2
                                                                                                                     have q72 := fun (q70 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit q10 q6)) => Iff.mp
                                                                                                                       (Tropic.Op.ltNot Mist.kit q6 q10) ht' (@Iff.mpr _ _ (@Tropic.Op.leSub _ q10 q6) (@Tropic.Step.sign_cover _ _ q70))
                                                                                                                     have q73 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q6
                                                                                                                     have q74 := @Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) q73 ht
                                                                                                                     have q75 := Mist.Rule.bridge_l q10 q6 false (Classical.byContradiction q72) q74
                                                                                                                     have q76 := Tropic.spot_intro Mist.kit q11 11 (Tropic.Op.sub Mist.kit (Real.log q10) q7) 35 rfl rfl
                                                                                                                     have q77 := Tropic.Lin.plus Mist.kit q11 true q9 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                       (Nat.pow 35 9))) 2) q69 (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Lin.ofGood _ _ true q9 false _ _ q76 q75)
                                                                                                                     have q82 := fun (q79 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 r)) => have q80 := (@Iff.mpr _
                                                                                                                       (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 r)) (Tropic.Op.leSub Mist.kit q8 r) q79 :);
                                                                                                                       (@Iff.mp (r < 1) _ (Tropic.Op.ltNot Mist.kit r q8) hs q80 :)
                                                                                                                     have q84 := fun (q1 : ¬d x y < r) => have q34 := (fun (q32 : ¬Tropic.Op.le Mist.kit r (d x y)) => q1 (Iff.mpr
                                                                                                                       (Tropic.Op.ltNot Mist.kit (d x y) r) q32) :); have q35 := (@Iff.mp _ (Tropic.Good Mist.kit true true
                                                                                                                       (Tropic.Op.sub Mist.kit r (d x y))) (Tropic.Op.leSub Mist.kit r (d x y)) (Classical.byContradiction q34) :);
                                                                                                                       have q38 := (Tropic.Lin.ofGood Mist.kit q11 true q9 true (Tropic.Op.sub Mist.kit (Real.log r) (Real.log (d x y)))
                                                                                                                       (Tropic.Pack.spot (Nat.pow 35 0)) q17 (Mist.Rule.bridge_lr r (d x y) false q35 q37) :); have q42 := (fun
                                                                                                                       (q39 : Tropic.Good Mist.kit false false (d x y)) => have q40 := (Mist.Rule.bridge_nn r (d x y) true q35
                                                                                                                       (Tropic.Step.of_zero Mist.kit (d x y) true q39) :); (@Iff.mp (0 < r)
                                                                                                                       (¬Tropic.Good Mist.kit true true r) q36 hr q40 :) :); have q50 := (Tropic.Step.prod_nz Mist.kit
                                                                                                                       (d x y) r q3 rfl q42 q49 :); have q51 := (Tropic.Step.of_zero Mist.kit q5 true (Mist.Rule.log_mul _ _ _ rfl q50) :);
                                                                                                                       have q52 := (Tropic.Lin.ofGood Mist.kit q11 true q9 true q5 (Tropic.Pack.spot (Nat.pow 35 4))
                                                                                                                       (Tropic.spot_intro Mist.kit q11 4 q5 35 rfl rfl) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                                       (Tropic.Pack.spot (Nat.pow 35 0))) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))) q52 :);
                                                                                                                       have q54 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q31) _ q53 :); have q59 := (fun
                                                                                                                       (q56 : ¬Tropic.Good Mist.kit true false (d x y)) => have q57 := (Mist.Rule.bridge_nn r (d x y) true q35
                                                                                                                       (Tropic.Step.sign_cover _ _ q56) :); (@Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q36 hr q57 :) :);
                                                                                                                       have q63 := (Tropic.Step.prod_sign _ _ _ q3 rfl _ _ (Classical.byContradiction q59) (Classical.byContradiction q62) :);
                                                                                                                       have q65 := (fun (q55 : Tropic.Good Mist.kit true true q3) => Tropic.Step.prod_nz Mist.kit (d x y) r q3
                                                                                                                       (@Eq.refl ℝ q3) q42 q49 (Tropic.Step.sign_zero _ _ q63 q55) :); have q66 := (Mist.Rule.bridge_lr q3 q6 false (@Iff.mp _ _
                                                                                                                       (@Tropic.Op.leSub _ q3 q6) (@Step.upper X K _ v W S d r x L y t c step)) q65 :); have q78 := (Tropic.Lin.plus _ _ _ _
                                                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Lin.ofGood _ _ true q9 true _ _ q24 q66) _ q77 :);
                                                                                                                       (Tropic.Lin.finish Mist.kit q11 true q9 true (Tropic.Pack.spot (Nat.pow 35 8)) (@Tropic.spot_intro _ _ 8 _ 35 rfl rfl)
                                                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                          (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                          (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                          (Nat.pow 35 1)) (Tropic.Pack.spot (Nat.pow 35 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))))
                                                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 5)))
                                                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap
                                                                                                                          (Tropic.Pack.spot (Nat.pow 35 5)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                          (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                          (Nat.pow 35 9))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                          (Nat.pow 35 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 2)) 4)))) (Tropic.Pack.swap
                                                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 7)))
                                                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                          (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                          (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                          (Nat.pow 35 9))) 2) (Tropic.Pack.spot (Nat.pow 35 11))))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q78) 1
                                                                                                                          (@Tropic.checked _ q11 _ 35 rfl rfl) (Mist.Rule.bridge_s q8 r false q82 q37) :)
                                                                                                                     exact Classical.byContradiction q84))
  let err u := c * g u y - g u x - t * L (g u)
  have err_bd (u m) : v (g m x * err u) * W x ^ 2 < v t * r ^ 2 := by
    have he : v (err u) * W x ≤ (v t / r) ^ 2 :=
      step.error _ (wide.mem u) (wide.bound u)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := DFunLike.coe v (g m x * err u)
     let q3 := DFunLike.coe v t
     let q4 : ℝ := Tropic.Op.pow Mist.kit (W x) 2
     let q5 : ℝ := Tropic.Op.mul Mist.kit q2 q4
     let q6 := Real.log q5
     let q7 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4)) q6
     let q8 : ℝ := Tropic.Op.pow Mist.kit r 2
     let q9 := Real.log q3
     let q10 : ℝ := Tropic.Op.mul Mist.kit q3 q8
     let q11 := Real.log q10
     let q12 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q8)) q11
     let q13 := DFunLike.coe v (err u)
     let q14 : ℝ := Tropic.Op.mul Mist.kit q13 (W x)
     let q15 := Real.log q14
     let q16 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q13) (Real.log (W x))) q15
     let q17 : ℝ := Tropic.Op.add Mist.kit q9 (Real.log (Tropic.Op.inv Mist.kit r))
     let q18 : ℝ := Tropic.Op.div Mist.kit q3 r
     let q19 := Real.log q18
     let q20 : ℝ := Tropic.Op.sub Mist.kit q17 q19
     let q21 : ℝ := Tropic.Op.pow Mist.kit q18 2
     let q22 := Real.log q21
     let q23 := DFunLike.coe v (g m x)
     let q24 : ℝ := Tropic.Op.mul Mist.kit q23 (W x)
     let q25 := Real.log q24
     let q26 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q23) (Real.log (W x))) q25
     let q27 : ℝ := Tropic.Step.one Mist.kit
     let q28 : ℝ := Tropic.Op.pow Mist.kit r 4
     let q29 : ℝ := Tropic.Op.sub Mist.kit (Real.log q28) q9
     let q30 : ℝ := Tropic.Op.mul Mist.kit q23 q13
     let q31 := Real.log q30
     let q32 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q23) (Real.log q13)) q31
     let q33 : (Tropic.Basis Mist.kit) := { base := 91, env := Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log (W x))
                                              (Tropic.fork Mist.kit 2 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q7) fun h => q6)
                                              (Tropic.fork Mist.kit 6 (fun h => Real.log q8) fun h => Real.log r))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q9) fun h => Tropic.Op.add Mist.kit q9
                                              (Real.log q8)) (Tropic.fork Mist.kit 10 (fun h => q12) fun h => q11)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit q11 q6) fun h => Real.log q13)
                                              (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.add Mist.kit (Real.log q13) (Real.log (W x))) (Tropic.fork Mist.kit 15 (fun h => q16) fun h => q15))))) (Tropic.fork Mist.kit 25
       (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 17 (fun h => Real.log (Tropic.Op.inv Mist.kit r)) fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 19 (fun h => q17) fun h => q20))
       (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 21 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit q15 q22) (Tropic.fork Mist.kit 24 (fun h => Real.log q23) fun h => Tropic.Op.add Mist.kit
       (Real.log q23) (Real.log (W x)))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 26 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit q25 (Real.log q27)) fun h =>
       Real.log q27)) (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q28) fun h => q29) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.add Mist.kit (Real.log q23) (Real.log q13)) (Tropic.fork Mist.kit 33 (fun h => q32)
       fun h => q31))))) }
     have q34 := Tropic.spot_intro Mist.kit q33 0 (Real.log q4) 91 rfl rfl
     have q35 := Tropic.spot_intro Mist.kit q33 1 (Real.log (W x)) 91 rfl rfl
     have q36 := Tropic.Lin.rscale _ _ _ _ q34 _ _ q35 _ _ (Mist.Rule.log_pow (W x) 2)
     have q37 := Tropic.spot_intro Mist.kit q33 2 (Real.log q2) 91 rfl rfl
     have q38 := Tropic.Lin.radd _ _ _ _ q37 _ _ q34 _ _ (@Tropic.spot_intro _ q33 3 _ 91 rfl rfl) rfl
     have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q36) _ q38
     have q40 := Tropic.spot_intro Mist.kit q33 6 (Real.log q8) 91 rfl rfl
     have q41 := Tropic.spot_intro Mist.kit q33 7 (Real.log r) 91 rfl rfl
     have q42 := Tropic.Lin.rscale Mist.kit q33 (Real.log q8) (Tropic.Pack.spot (Nat.pow 91 6)) q40 (Real.log r) (Tropic.Pack.spot (Nat.pow 91 7)) q41 1 2 (Mist.Rule.log_pow r 2)
     have q43 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q33 q9 _ (@Tropic.spot_intro _ q33 8 q9 91 rfl rfl) _ _ q40 _ _ (@Tropic.spot_intro _ q33 9 _ 91 rfl rfl) rfl)
     have q44 := Tropic.spot_intro Mist.kit q33 3 (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4)) 91 rfl rfl
     have q45 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4)) q6
     have q46 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 4 q7 91 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 5 q6 91 rfl rfl) _ _ q44 q45
     have q47 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q46) _ (Tropic.Lin.rzPlus _ _ _ q42 _ q43)
     have q48 := Tropic.spot_intro Mist.kit q33 12 (Tropic.Op.sub Mist.kit q11 q6) 91 rfl rfl
     have q49 := Tropic.Lin.radd _ _ _ _ q48 _ _ (Tropic.spot_intro Mist.kit q33 5 q6 91 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 11 q11 91 rfl rfl) (Tropic.Op.subRow Mist.kit q11 q6)
     have q50 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q33 _ _ (@Tropic.spot_intro _ q33 13 _ 91 rfl rfl) _ _ q35 _ _ (@Tropic.spot_intro _ q33 14 _ 91 rfl rfl) rfl)
     have q51 := Tropic.spot_intro Mist.kit q33 9 (Tropic.Op.add Mist.kit q9 (Real.log q8)) 91 rfl rfl
     have q52 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q8)) q11
     have q53 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 10 q12 91 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 11 q11 91 rfl rfl) _ _ q51 q52
     have q54 := Tropic.Lin.rzPlus _ _ _ q53 _ (Tropic.Lin.rzPlus _ _ _ q49 _ q50)
     have q55 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.radd _ q33 _ _ (@Tropic.spot_intro _ q33 17 _ 91 rfl rfl) _ _ q41 _ _ (@Tropic.spot_intro _ q33 18 _ 91 rfl rfl) (@Mist.Rule.log_inv r))) 2
     have q56 := Tropic.Lin.rzPlus _ _ _ q55 _ (@Tropic.Lin.rzTimes _ q33 _ (@Tropic.Lin.radd _ q33 q9 _ (@Tropic.spot_intro _ q33 8 q9 91 rfl rfl) _ _ (@Tropic.spot_intro _ q33 17 _ 91 rfl rfl) q17 _
       (@Tropic.spot_intro _ q33 19 q17 91 rfl rfl) rfl) 2)
     have q57 := Tropic.spot_intro Mist.kit q33 14 (Tropic.Op.add Mist.kit (Real.log q13) (Real.log (W x))) 91 rfl rfl
     have q58 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q13) (Real.log (W x))) q15
     have q59 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 15 q16 91 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 16 q15 91 rfl rfl) _ _ q57 q58
     have q60 := Tropic.Lin.rzPlus _ _ _ q54 _ (Tropic.Lin.rzPlus _ _ _ q59 _ q56)
     have q61 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q39 _ q47) _ q60
     have q62 := Tropic.Lin.radd Mist.kit q33 q20 (Tropic.Pack.spot (Nat.pow 91 20)) (Tropic.spot_intro Mist.kit q33 20 q20 91 rfl rfl) q19 (Tropic.Pack.spot (Nat.pow 91 21)) (Tropic.spot_intro Mist.kit q33 21 q19 91 rfl rfl) q17
       (Tropic.Pack.spot (Nat.pow 91 19)) (Tropic.spot_intro Mist.kit q33 19 q17 91 rfl rfl) (Tropic.Op.subRow Mist.kit q17 q19)
     have q63 := Tropic.Lin.rzNeg Mist.kit q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 20)) (Tropic.Pack.spot (Nat.pow 91 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 19)))) q62
     have q64 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q63 2) _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.rscale _ q33 q22 _ (@Tropic.spot_intro _ q33 22 q22 91 rfl rfl) q19 _ (Tropic.spot_intro Mist.kit q33 21 q19 91 rfl rfl) 1 2
       (@Mist.Rule.log_pow q18 2)))
     have q65 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q33 _ _ (@Tropic.spot_intro _ q33 24 _ 91 rfl rfl) _ _ q35 _ _ (@Tropic.spot_intro _ q33 25 _ 91 rfl rfl) rfl)
     have q66 := Tropic.spot_intro Mist.kit q33 25 (Tropic.Op.add Mist.kit (Real.log q23) (Real.log (W x))) 91 rfl rfl
     have q67 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q23) (Real.log (W x))) q25
     have q68 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 26 q26 91 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 27 q25 91 rfl rfl) _ _ q66 q67
     have q69 := Tropic.spot_intro Mist.kit q33 23 (Tropic.Op.sub Mist.kit q15 q22) 91 rfl rfl
     have q70 := Tropic.Lin.radd _ _ _ _ q69 _ _ (Tropic.spot_intro Mist.kit q33 22 q22 91 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 16 q15 91 rfl rfl) (Tropic.Op.subRow Mist.kit q15 q22)
     have q71 := Tropic.Lin.rzPlus _ _ _ q70 _ (Tropic.Lin.rzPlus _ _ _ q65 _ q68)
     have q72 := Tropic.spot_intro Mist.kit q33 30 (Real.log q28) 91 rfl rfl
     have q73 := Tropic.Lin.rscale _ _ _ _ q72 _ _ q41 _ _ (Mist.Rule.log_pow r 4)
     have q74 := Tropic.Lin.radd Mist.kit q33 q29 (Tropic.Pack.spot (Nat.pow 91 31)) (Tropic.spot_intro Mist.kit q33 31 q29 91 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 91 8)) (Tropic.spot_intro Mist.kit q33 8 q9 91 rfl rfl) (Real.log q28)
       (Tropic.Pack.spot (Nat.pow 91 30)) q72 (Tropic.Op.subRow Mist.kit (Real.log q28) q9)
     have q75 := Tropic.Lin.rzNeg Mist.kit q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 31)) (Tropic.Pack.spot (Nat.pow 91 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 30)))) q74
     have q76 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q73) _ q75
     have q77 := Tropic.spot_intro Mist.kit q33 29 (Real.log q27) 91 rfl rfl
     have q78 := Tropic.spot_intro Mist.kit q33 28 (Tropic.Op.sub Mist.kit q25 (Real.log q27)) 91 rfl rfl
     have q79 := Tropic.Lin.radd _ _ _ _ q78 _ _ q77 _ _ (Tropic.spot_intro Mist.kit q33 27 q25 91 rfl rfl) (Tropic.Op.subRow Mist.kit q25 (Real.log q27))
     have q80 := Mist.Rule.eq_log _ _ (@Mist.Abs.mul K qi1 v (g m x) (err u))
     have q81 := Tropic.Lin.req Mist.kit q33 (Real.log q2) (Tropic.Pack.spot (Nat.pow 91 2)) q37 q31 (Tropic.Pack.spot (Nat.pow 91 34)) (Tropic.spot_intro Mist.kit q33 34 q31 91 rfl rfl) q80
     have q82 := Tropic.Lin.rzNeg Mist.kit q33 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 34)))) q81
     have q83 := Tropic.spot_intro Mist.kit q33 32 (Tropic.Op.add Mist.kit (Real.log q23) (Real.log q13)) 91 rfl rfl
     have q84 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q23) (Real.log q13)) q31
     have q85 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 33 q32 91 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 34 q31 91 rfl rfl) _ _ q83 q84
     have q86 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q85) _ q82
     have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q33 _ _ (@Tropic.spot_intro _ q33 24 _ 91 rfl rfl) _ _ (@Tropic.spot_intro _ q33 13 _ 91 rfl rfl) _ _ (@Tropic.spot_intro _ q33 32 _ 91 rfl rfl) rfl) _ q86
     have q88 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q79 _ q76) _ q87
     have q89 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q64 _ q71) _ q88
     have q90 := Tropic.Lin.ofZero _ _ true q29 _ (Tropic.Lin.rzPlus _ _ _ q61 _ q89)
     have q91 := Tropic.spot_intro Mist.kit q33 18 (Tropic.Step.zero Mist.kit) 91 rfl rfl
     have q92 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q93 := Tropic.Lin.ofGood Mist.kit q33 true q29 true (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 91 18)) q91 q92
     have q94 := Tropic.Lin.times Mist.kit q33 true q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 18))) q93 2
     have q97 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q3
     have q99 := fun (q96 : Tropic.Good Mist.kit false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good Mist.kit true true q3) q97 ht (Tropic.Step.of_zero Mist.kit q3 true q96)
     have q104 := fun (q101 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q28 q3)) => have q102 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q28 q3)) (Tropic.Op.leSub Mist.kit q28 q3) q101 :);
       (Iff.mp (Tropic.Op.ltNot Mist.kit q3 q28) ht' q102 :)
     have q108 := fun (q100 : Tropic.Good Mist.kit false false q8) => have q105 := (@Iff.mp (Tropic.Good Mist.kit false false q8) (Tropic.Good Mist.kit false false r) (Tropic.Step.pow_zero_link Mist.kit r q8 1 rfl) q100 :);
       have q106 := (@Iff.mpr (Tropic.Good Mist.kit false false q28) (Tropic.Good Mist.kit false false r) (Tropic.Step.pow_zero_link Mist.kit r q28 3 rfl) q105 :);
       (Mist.Rule.bridge_pn q28 q3 false q104 (@And.left _ _ (@Mist.Abs.basic K _ v t)) (Tropic.Step.of_zero Mist.kit q28 true q106) :)
     have q109 := Tropic.Step.prod_sign Mist.kit q3 q8 q10 rfl false false (@And.left _ _ (@Mist.Abs.basic K _ v t)) (Tropic.Step.pow_even Mist.kit r q8 1 rfl)
     have q115 := Mist.Rule.eq_sign _ _ false (@Mist.Abs.mul K qi1 v (g m x) (err u))
     have q116 := Tropic.Step.prod_sign Mist.kit q23 q13 q30 rfl false false (@And.left _ _ (@Mist.Abs.basic K _ v _)) (@And.left _ _ (@Mist.Abs.basic K _ v _))
     have q117 := @Iff.mpr (Tropic.Good Mist.kit true false q2) (Tropic.Good Mist.kit true false q30) q115 q116
     have q127 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (W x)
     have q128 := Tropic.Step.pow_zero_link Mist.kit (W x) q4 1 rfl
     have q131 := fun (q126 : Tropic.Good Mist.kit false false q4) => have q129 := (@Iff.mp (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false (W x)) q128 q126 :);
       (@Iff.mp (0 < W x) (¬Tropic.Good Mist.kit true true (W x)) q127 wx (Tropic.Step.of_zero Mist.kit (W x) true q129) :)
     have q136 := Tropic.Step.prod_nz Mist.kit q3 q8 q10 (@Eq.refl ℝ q10) q99 q108
     have q137 := Tropic.Step.of_zero Mist.kit q12 true (Mist.Rule.log_mul _ _ _ rfl q136)
     have q138 := Tropic.Lin.ofGood Mist.kit q33 true q29 true q12 (Tropic.Pack.spot (Nat.pow 91 10)) (Tropic.spot_intro Mist.kit q33 10 q12 91 rfl rfl) q137
     have q141 := fun (q139 : Tropic.Good Mist.kit true true q10) => Tropic.Step.prod_nz Mist.kit q3 q8 q10 (@Eq.refl ℝ q10) q99 q108 (Tropic.Step.sign_zero _ _ q109 q139)
     have q144 := Mist.Rule.eq_sign _ _ true (@Mist.Abs.mul K qi1 v (g m x) (err u))
     have q153 := fun (q151 : Tropic.Good Mist.kit false false (W x)) => @Iff.mp (0 < W x) (¬Tropic.Good Mist.kit true true (W x)) q127 wx (Tropic.Step.of_zero Mist.kit (W x) true q151)
     have q161 := Tropic.Step.inv_good Mist.kit r (Tropic.Op.inv Mist.kit r) rfl false false
     have q164 := fun (q160 : Tropic.Good Mist.kit false false (Tropic.Op.inv Mist.kit r)) => have q162 := (@Iff.mpr (Tropic.Good Mist.kit false false q28) (Tropic.Good Mist.kit false false r)
       (Tropic.Step.pow_zero_link Mist.kit r q28 3 rfl) (Iff.mp q161 q160) :); (Mist.Rule.bridge_pn q28 q3 false q104 (@And.left _ _ (@Mist.Abs.basic K _ v t)) (Tropic.Step.of_zero Mist.kit q28 true q162) :)
     have q165 := Tropic.Step.prod_nz Mist.kit q3 (Tropic.Op.inv Mist.kit r) q18 (Tropic.Op.divRow Mist.kit q3 r) q99 q164
     have q166 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q3 r) q165
     have q167 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro Mist.kit q33 20 q20 91 rfl rfl) (Tropic.Step.of_zero Mist.kit q20 false q166)
     have q168 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 91 20)) q167 2
     have q172 := fun (q170 : ¬Tropic.Good Mist.kit true false (W x)) => @Iff.mp (0 < W x) (¬Tropic.Good Mist.kit true true (W x)) q127 wx (Tropic.Step.sign_cover _ _ q170)
     have q173 := Tropic.Step.prod_sign _ q13 _ q14 rfl false _ (@And.left _ _ (@Mist.Abs.basic K _ v _)) (Classical.byContradiction q172)
     have q176 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q14 q21)) (Tropic.Op.leSub Mist.kit q14 q21) he
     have q189 := Tropic.Step.of_zero Mist.kit (Real.log q27) true Real.log_one
     have q191 := Tropic.Step.prod_sign _ q23 _ q24 rfl false _ (@And.left _ _ (@Mist.Abs.basic K _ v _)) (Classical.byContradiction q172)
     have q194 := @Iff.mp (q23 * W x ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q24 q27)) (Tropic.Op.leSub Mist.kit q24 q27) (Wide.bound wide m x)
     have q202 := Mist.Rule.bridge_s q28 q3 false q104 (@Iff.mp _ _ q97 ht)
     have q204 := fun (q1 : (¬q2 * W x ^ 2 < q3 * r ^ 2 :)) => have q112 := (fun (q110 : ¬Tropic.Op.le Mist.kit q10 q5) => q1 (Iff.mpr (Tropic.Op.ltNot Mist.kit q5 q10) q110) :); have q113 := (@Iff.mp _ (Tropic.Good Mist.kit true true
       (Tropic.Op.sub Mist.kit q10 q5)) (Tropic.Op.leSub Mist.kit q10 q5) (Classical.byContradiction q112) :); have q121 := (fun (q114 : ¬Tropic.Good Mist.kit true false q4) => have q118 := (Tropic.Step.prod_sign _ _ q4 q5 rfl _ true q117
       (Tropic.Step.sign_cover _ _ q114) :); have q119 := (Tropic.Step.sign_zero _ _ q109 (Mist.Rule.bridge_nn q10 q5 true q113 q118) :); (Tropic.Step.prod_nz Mist.kit q3 q8 q10 (@Eq.refl ℝ q10) q99 q108 q119 :) :); have q125 := (fun
       (q95 : Tropic.Good Mist.kit false false q2) => have q122 := (Tropic.Step.prod_sign _ _ _ q5 rfl _ _ (Tropic.Step.of_zero Mist.kit q2 true q95) (Classical.byContradiction q121) :); have q123 := (Tropic.Step.sign_zero _ _ q109
       (Mist.Rule.bridge_nn q10 q5 true q113 q122) :); (Tropic.Step.prod_nz Mist.kit q3 q8 q10 (@Eq.refl ℝ q10) q99 q108 q123 :) :); have q132 := (Tropic.Step.prod_nz Mist.kit q2 q4 q5 rfl q125 q131 :);
       have q133 := (Tropic.Step.of_zero Mist.kit q7 false (Mist.Rule.log_mul _ _ _ rfl q132) :); have q134 := (Tropic.Lin.ofGood Mist.kit q33 true q29 false q7 (Tropic.Pack.spot (Nat.pow 91 4))
       (Tropic.spot_intro Mist.kit q33 4 q7 91 rfl rfl) q133 :); have q135 := (Tropic.Lin.plus Mist.kit q33 true q29 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 18))) 2) q94 (Tropic.Pack.spot (Nat.pow 91 4)) q134 :);
       have q142 := (Tropic.Lin.ofGood _ _ true q29 true _ _ q48 (Mist.Rule.bridge_lr q10 q5 false q113 q141) :); have q150 := (fun (q143 : Tropic.Good Mist.kit false false q13) => have q145 := (Tropic.Step.prod_sign _ q23 _ q30 rfl false _
       (@And.left _ _ (@Mist.Abs.basic K _ v _)) (Tropic.Step.of_zero Mist.kit q13 true q143) :); have q146 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q30) q144 q145 :);
       have q147 := (Tropic.Step.prod_sign _ _ _ q5 rfl _ _ q146 (Classical.byContradiction q121) :); have q148 := (Tropic.Step.sign_zero _ _ q109 (Mist.Rule.bridge_nn q10 q5 true q113 q147) :); (Tropic.Step.prod_nz Mist.kit q3 q8 q10
       (@Eq.refl ℝ q10) q99 q108 q148 :) :); have q154 := (Tropic.Step.prod_nz Mist.kit q13 (W x) q14 rfl q150 q153 :); have q155 := (Tropic.Step.of_zero Mist.kit q16 true (Mist.Rule.log_mul _ _ _ rfl q154) :);
       have q156 := (Tropic.Lin.ofGood Mist.kit q33 true q29 true q16 (Tropic.Pack.spot (Nat.pow 91 15)) (Tropic.spot_intro Mist.kit q33 15 q16 91 rfl rfl) q155 :); have q157 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 91 12))) q142 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 15))) q156 :); have q158 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 10))) q138 _ q157 :); have q159 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q90 _ q135) _ q158 :); have q175 := (fun (q169 : Tropic.Good Mist.kit true true q14) => Tropic.Step.prod_nz Mist.kit q13 (W x) q14 rfl q150 q153 (Tropic.Step.sign_zero _ _ q173 q169) :);
       have q177 := (Tropic.Lin.ofGood _ _ true q29 true _ _ q69 (Mist.Rule.bridge_lr q14 q21 false q176 q175) :); have q184 := (fun (q178 : Tropic.Good Mist.kit false false q23) =>
       have q179 := (Tropic.Step.prod_sign _ _ q13 q30 rfl _ false (Tropic.Step.of_zero Mist.kit q23 true q178) (@And.left _ _ (@Mist.Abs.basic K _ v _)) :); have q180 := (@Iff.mpr (Tropic.Good Mist.kit true true q2)
       (Tropic.Good Mist.kit true true q30) q144 q179 :); have q181 := (Tropic.Step.prod_sign _ _ _ q5 rfl _ _ q180 (Classical.byContradiction q121) :); have q182 := (Tropic.Step.sign_zero _ _ q109
       (Mist.Rule.bridge_nn q10 q5 true q113 q181) :); (Tropic.Step.prod_nz Mist.kit q3 q8 q10 (@Eq.refl ℝ q10) q99 q108 q182 :) :); have q185 := (Tropic.Step.prod_nz Mist.kit q23 (W x) q24 rfl q184 q153 :);
       have q186 := (Tropic.Step.of_zero Mist.kit q26 true (Mist.Rule.log_mul _ _ _ rfl q185) :); have q187 := (Tropic.Lin.ofGood Mist.kit q33 true q29 true q26 (Tropic.Pack.spot (Nat.pow 91 26))
       (Tropic.spot_intro Mist.kit q33 26 q26 91 rfl rfl) q186 :); have q188 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 23))) q177 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 26))) q187 :);
       have q193 := (fun (q190 : Tropic.Good Mist.kit true true q24) => Tropic.Step.prod_nz Mist.kit q23 (W x) q24 rfl q184 q153 (Tropic.Step.sign_zero _ _ q191 q190) :); have q195 := (Tropic.Lin.ofGood _ _ true q29 true _ _ q78
       (Mist.Rule.bridge_lr q24 q27 false q194 q193) :); have q196 := (Tropic.Step.prod_nz Mist.kit q23 q13 q30 rfl q184 q150 :); have q197 := (Tropic.Step.of_zero Mist.kit q32 false (Mist.Rule.log_mul _ _ _ rfl q196) :);
       have q198 := (Tropic.Lin.ofGood Mist.kit q33 true q29 false q32 (Tropic.Pack.spot (Nat.pow 91 33)) (Tropic.spot_intro Mist.kit q33 33 q32 91 rfl rfl) q197 :); have q199 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 91 28))) q195 (Tropic.Pack.spot (Nat.pow 91 33)) q198 :); have q200 := (Tropic.Lin.plus Mist.kit q33 true q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 29))) (Tropic.Lin.ofGood _ _ _ q29 _ _ _ q77 q189)
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 28))) (Tropic.Pack.spot (Nat.pow 91 33))) q199 :); have q201 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q168 _ q188) _ q200 :);
       (Tropic.Lin.finish Mist.kit q33 true q29 true (Tropic.Pack.spot (Nat.pow 91 31)) (@Tropic.spot_intro _ _ 31 _ 91 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 91 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 91 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 91 2)) (Tropic.Pack.spot (Nat.pow 91 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 4))
          (Tropic.Pack.spot (Nat.pow 91 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 91 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 91 7)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 8)) (Tropic.Pack.spot (Nat.pow 91 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 9))))))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 10)) (Tropic.Pack.spot (Nat.pow 91 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 9)))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 12)) (Tropic.Pack.spot (Nat.pow 91 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 91 13)) (Tropic.Pack.spot (Nat.pow 91 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 15))
          (Tropic.Pack.spot (Nat.pow 91 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 14)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 17))
          (Tropic.Pack.spot (Nat.pow 91 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 18))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 8)) (Tropic.Pack.spot (Nat.pow 91 17)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 19)))) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 20))
          (Tropic.Pack.spot (Nat.pow 91 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 19))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 91 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 91 21)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 23)) (Tropic.Pack.spot (Nat.pow 91 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 16))))
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 24)) (Tropic.Pack.spot (Nat.pow 91 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 25))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 26)) (Tropic.Pack.spot (Nat.pow 91 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 25))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 91 28)) (Tropic.Pack.spot (Nat.pow 91 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 27)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 91 30)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 91 7)) 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 31)) (Tropic.Pack.spot (Nat.pow 91 8)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 30))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 24)) (Tropic.Pack.spot (Nat.pow 91 13))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 91 32)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 33)) (Tropic.Pack.spot (Nat.pow 91 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 32)))))
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 91 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 34)))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 18))) 2)
          (Tropic.Pack.spot (Nat.pow 91 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 12))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 91 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 91 20)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 23))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 91 26))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 29))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 91 28))) (Tropic.Pack.spot (Nat.pow 91 33))))))
          (Tropic.Lin.plus _ _ _ _ _ q159 _ q201) 0 (@Tropic.checked _ q33 _ 91 rfl rfl) q202 :)
     exact Classical.byContradiction q204)
  refine ⟨i, k, ?_⟩
  have big : v t * r ^ 2 ≤ v (c * (g i x * g k y - g k x * g i y)) * W x ^ 2 := by
    rw [map_mul, sq (W x)]
    rw [← step.weight] at hik
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := DFunLike.coe v t
     let q3 := DFunLike.coe v c
     let q4 := DFunLike.coe v (g i x * g k y - g k x * g i y)
     let q5 : ℝ := Tropic.Op.pow Mist.kit r 2
     let q6 : ℝ := Tropic.Op.add Mist.kit (Real.log q2) (Real.log q5)
     let q7 : ℝ := Tropic.Op.mul Mist.kit q2 q5
     let q8 := Real.log q7
     let q9 : ℝ := Tropic.Op.sub Mist.kit q6 q8
     let q10 := Real.log q4
     let q11 : ℝ := Tropic.Op.add Mist.kit (Real.log q3) q10
     let q12 : ℝ := Tropic.Op.mul Mist.kit q3 q4
     let q13 := Real.log q12
     let q14 : ℝ := Tropic.Op.sub Mist.kit q11 q13
     let q15 : ℝ := Tropic.Op.add Mist.kit (Real.log (W x)) (Real.log (W x))
     let q16 : ℝ := Tropic.Op.mul Mist.kit (W x) (W x)
     let q17 := Real.log q16
     let q18 : ℝ := Tropic.Op.sub Mist.kit q15 q17
     let q19 : ℝ := Tropic.Op.mul Mist.kit q12 q16
     let q20 := Real.log q19
     let q21 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q13 q17) q20
     let q22 : ℝ := Tropic.Op.sub Mist.kit q8 q20
     let q23 : ℝ := Tropic.Op.add Mist.kit (Real.log q2) (Real.log r)
     let q24 : ℝ := Tropic.Op.mul Mist.kit q2 r
     let q25 := Real.log q24
     let q26 : ℝ := Tropic.Op.sub Mist.kit q23 q25
     let q27 : ℝ := Tropic.Op.mul Mist.kit r (d x y)
     let q28 := Real.log q27
     let q29 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log r) (Real.log (d x y))) q28
     let q30 : ℝ := Tropic.Op.mul Mist.kit q4 (W x)
     let q31 := Real.log q30
     let q32 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q10 (Real.log (W x))) q31
     let q33 : ℝ := Tropic.Op.mul Mist.kit q3 (W x)
     let q34 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log (W x))) (Real.log q33)
     let q35 : ℝ := Tropic.Op.add Mist.kit q31 (Real.log q33)
     let q36 : ℝ := Tropic.Op.mul Mist.kit q30 q33
     let q37 := Real.log q36
     let q38 : ℝ := Tropic.Op.sub Mist.kit q35 q37
     let q39 : (Tropic.Basis Mist.kit) := { base := 79, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log r)
                                              (Tropic.fork Mist.kit 2 (fun h => Real.log q2) fun h => q6)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q9) fun h => q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q3)
                                              (Tropic.fork Mist.kit 7 (fun h => q10) fun h => q11)))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q14) fun h => q13) (Tropic.fork Mist.kit 11 (fun h =>
                                              Real.log (W x)) fun h => q15)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q18) fun h => q17) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit q13 q17)
                                              (Tropic.fork Mist.kit 16 (fun h => q21) fun h => q20))))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => q22) fun h => q23)
       (Tropic.fork Mist.kit 20 (fun h => q26) fun h => q25)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit q25 (Real.log (d x y))) fun h => Real.log (d x y)) (Tropic.fork Mist.kit 24 (fun h =>
       Tropic.Op.add Mist.kit (Real.log r) (Real.log (d x y))) (Tropic.fork Mist.kit 25 (fun h => q29) fun h => q28)))) (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit q10
       (Real.log (W x))) fun h => q32) (Tropic.fork Mist.kit 29 (fun h => q31) (Tropic.fork Mist.kit 30 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log (W x))) fun h => q34))) (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32
       (fun h => Real.log q33) fun h => q35) (Tropic.fork Mist.kit 34 (fun h => q38) (Tropic.fork Mist.kit 35 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q28 q37))))) }
     have q40 := Tropic.spot_intro Mist.kit q39 0 (Real.log q5) 79 rfl rfl
     have q41 := Tropic.spot_intro Mist.kit q39 1 (Real.log r) 79 rfl rfl
     have q42 := Tropic.Lin.rscale _ _ _ _ q40 _ _ q41 _ _ (Mist.Rule.log_pow r 2)
     have q43 := Tropic.spot_intro Mist.kit q39 2 (Real.log q2) 79 rfl rfl
     have q44 := Tropic.Lin.radd _ _ _ _ q43 _ _ q40 _ _ (Tropic.spot_intro Mist.kit q39 3 q6 79 rfl rfl) rfl
     have q45 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q42) _ q44
     have q46 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q39 9 q14 79 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q39 10 q13 79 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q39 8 q11 79 rfl rfl) (Tropic.Op.subRow Mist.kit q11 q13)
     have q47 := Tropic.spot_intro Mist.kit q39 6 (Real.log q3) 79 rfl rfl
     have q48 := Tropic.Lin.radd _ _ _ _ q47 _ _ (Tropic.spot_intro Mist.kit q39 7 q10 79 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q39 8 q11 79 rfl rfl) (@Eq.refl ℝ q11)
     have q49 := Tropic.Lin.rzNeg Mist.kit q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 6)) (Tropic.Pack.spot (Nat.pow 79 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 8)))) q48
     have q50 := Tropic.Lin.radd Mist.kit q39 q9 (Tropic.Pack.spot (Nat.pow 79 4)) (Tropic.spot_intro Mist.kit q39 4 q9 79 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 79 5)) (Tropic.spot_intro Mist.kit q39 5 q8 79 rfl rfl) q6 (Tropic.Pack.spot
       (Nat.pow 79 3)) (Tropic.spot_intro Mist.kit q39 3 q6 79 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q8)
     have q51 := Tropic.Lin.rzNeg Mist.kit q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 4)) (Tropic.Pack.spot (Nat.pow 79 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 3)))) q50
     have q52 := Tropic.Lin.rzPlus _ _ _ q51 _ (Tropic.Lin.rzPlus _ _ _ q49 _ q46)
     have q53 := Tropic.Lin.radd Mist.kit q39 q18 (Tropic.Pack.spot (Nat.pow 79 13)) (Tropic.spot_intro Mist.kit q39 13 q18 79 rfl rfl) q17 (Tropic.Pack.spot (Nat.pow 79 14)) (Tropic.spot_intro Mist.kit q39 14 q17 79 rfl rfl) q15
       (Tropic.Pack.spot (Nat.pow 79 12)) (Tropic.spot_intro Mist.kit q39 12 q15 79 rfl rfl) (Tropic.Op.subRow Mist.kit q15 q17)
     have q54 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q39 q13 _ (Tropic.spot_intro Mist.kit q39 10 q13 79 rfl rfl) q17 _ (Tropic.spot_intro Mist.kit q39 14 q17 79 rfl rfl) _ _ (@Tropic.spot_intro _ q39 15 _ 79 rfl rfl) rfl)
     have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q39 _ (@Tropic.Lin.radd _ q39 _ _ (@Tropic.spot_intro _ q39 11 _ 79 rfl rfl) _ _ (@Tropic.spot_intro _ q39 11 _ 79 rfl rfl) q15 _
       (@Tropic.spot_intro _ q39 12 q15 79 rfl rfl) rfl)) _ (Tropic.Lin.rzPlus _ _ _ q53 _ q54)
     have q56 := Tropic.Lin.radd Mist.kit q39 q22 (Tropic.Pack.spot (Nat.pow 79 18)) (Tropic.spot_intro Mist.kit q39 18 q22 79 rfl rfl) q20 (Tropic.Pack.spot (Nat.pow 79 17)) (Tropic.spot_intro Mist.kit q39 17 q20 79 rfl rfl) q8
       (Tropic.Pack.spot (Nat.pow 79 5)) (Tropic.spot_intro Mist.kit q39 5 q8 79 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q20)
     have q57 := Tropic.Lin.rzNeg Mist.kit q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 18)) (Tropic.Pack.spot (Nat.pow 79 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 5)))) q56
     have q58 := Tropic.Lin.radd _ _ _ _ q43 _ _ q41 _ _ (Tropic.spot_intro Mist.kit q39 19 q23 79 rfl rfl) rfl
     have q59 := Tropic.Lin.rzPlus _ _ _ q57 _ (Tropic.Lin.rzNeg _ _ _ q58)
     have q60 := Tropic.spot_intro Mist.kit q39 15 (Tropic.Op.add Mist.kit q13 q17) 79 rfl rfl
     have q61 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q13 q17) q20
     have q62 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q39 16 q21 79 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q39 17 q20 79 rfl rfl) _ _ q60 q61
     have q63 := Tropic.Lin.rzPlus _ _ _ q55 _ (Tropic.Lin.rzPlus _ _ _ q62 _ q59)
     have q64 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q45 _ q52) _ q63
     have q65 := Tropic.spot_intro Mist.kit q39 23 (Real.log (d x y)) 79 rfl rfl
     have q66 := Tropic.spot_intro Mist.kit q39 24 (Tropic.Op.add Mist.kit (Real.log r) (Real.log (d x y))) 79 rfl rfl
     have q67 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q41 _ _ q65 _ _ q66 rfl)
     have q68 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log r) (Real.log (d x y))) q28
     have q69 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q39 25 q29 79 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q39 26 q28 79 rfl rfl) _ _ q66 q68
     have q70 := Tropic.Lin.rzPlus _ _ _ q69 _ (@Tropic.Lin.radd _ q39 q10 _ (Tropic.spot_intro Mist.kit q39 7 q10 79 rfl rfl) _ _ (@Tropic.spot_intro _ q39 11 _ 79 rfl rfl) _ _ (@Tropic.spot_intro _ q39 27 _ 79 rfl rfl) rfl)
     have q71 := Tropic.Lin.radd Mist.kit q39 q26 (Tropic.Pack.spot (Nat.pow 79 20)) (Tropic.spot_intro Mist.kit q39 20 q26 79 rfl rfl) q25 (Tropic.Pack.spot (Nat.pow 79 21)) (Tropic.spot_intro Mist.kit q39 21 q25 79 rfl rfl) q23
       (Tropic.Pack.spot (Nat.pow 79 19)) (Tropic.spot_intro Mist.kit q39 19 q23 79 rfl rfl) (Tropic.Op.subRow Mist.kit q23 q25)
     have q72 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q39 22 _ 79 rfl rfl) _ _ q65 _ _ (Tropic.spot_intro Mist.kit q39 21 q25 79 rfl rfl) (Tropic.Op.subRow Mist.kit q25 (Real.log (d x y)))
     have q73 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q71 _ q72) _ (Tropic.Lin.rzPlus _ _ _ q67 _ q70)
     have q74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q39 _ _ q47 _ _ (@Tropic.spot_intro _ q39 11 _ 79 rfl rfl) _ _ (@Tropic.spot_intro _ q39 30 _ 79 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q39 _ (@Tropic.Lin.radd _ q39 q34 _
       (@Tropic.spot_intro _ q39 31 q34 79 rfl rfl) _ _ (@Tropic.spot_intro _ q39 32 _ 79 rfl rfl) _ _ (@Tropic.spot_intro _ q39 30 _ 79 rfl rfl) (@Tropic.Op.subRow _ _ _)))
     have q75 := Tropic.spot_intro Mist.kit q39 27 (Tropic.Op.add Mist.kit q10 (Real.log (W x))) 79 rfl rfl
     have q76 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q10 (Real.log (W x))) q31
     have q77 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q39 28 q32 79 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q39 29 q31 79 rfl rfl) _ _ q75 q76
     have q78 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q77) _ q74
     have q79 := Tropic.spot_intro Mist.kit q39 32 (Real.log q33) 79 rfl rfl
     have q80 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q39 29 q31 79 rfl rfl) _ _ q79 _ _ (Tropic.spot_intro Mist.kit q39 33 q35 79 rfl rfl) rfl
     have q81 := Tropic.Lin.radd Mist.kit q39 q38 (Tropic.Pack.spot (Nat.pow 79 34)) (Tropic.spot_intro Mist.kit q39 34 q38 79 rfl rfl) q37 (Tropic.Pack.spot (Nat.pow 79 35)) (Tropic.spot_intro Mist.kit q39 35 q37 79 rfl rfl) q35
       (Tropic.Pack.spot (Nat.pow 79 33)) (Tropic.spot_intro Mist.kit q39 33 q35 79 rfl rfl) (Tropic.Op.subRow Mist.kit q35 q37)
     have q82 := Tropic.Lin.rzNeg Mist.kit q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 34)) (Tropic.Pack.spot (Nat.pow 79 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 33)))) q81
     have q83 := Tropic.spot_intro Mist.kit q39 36 (Tropic.Op.sub Mist.kit q28 q37) 79 rfl rfl
     have q84 := Tropic.Lin.radd _ _ _ _ q83 _ _ (Tropic.spot_intro Mist.kit q39 35 q37 79 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q39 26 q28 79 rfl rfl) (Tropic.Op.subRow Mist.kit q28 q37)
     have q85 := Tropic.Lin.rzPlus _ _ _ q80 _ (Tropic.Lin.rzPlus _ _ _ q82 _ q84)
     have q86 := Tropic.Lin.rzPlus _ _ _ q73 _ (Tropic.Lin.rzPlus _ _ _ q78 _ q85)
     have q87 := Tropic.Lin.ofZero _ _ true q22 _ (Tropic.Lin.rzPlus _ _ _ q64 _ q86)
     have q89 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q2
     have q91 := fun (q88 : Tropic.Good Mist.kit false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q89 ht (Tropic.Step.of_zero Mist.kit q2 true q88)
     let q94 : ℝ := Tropic.Op.pow Mist.kit r 4
     have q96 := fun (q93 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q94 q2)) => have q95 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q94 q2)) (Tropic.Op.leSub Mist.kit q94 q2) q93 :);
       (Iff.mp (Tropic.Op.ltNot Mist.kit q2 q94) ht' q95 :)
     have q100 := fun (q92 : Tropic.Good Mist.kit false false q5) => have q97 := (@Iff.mp (Tropic.Good Mist.kit false false q5) (Tropic.Good Mist.kit false false r) (Tropic.Step.pow_zero_link Mist.kit r q5 1 rfl) q92 :);
       have q98 := (@Iff.mpr (Tropic.Good Mist.kit false false q94) (Tropic.Good Mist.kit false false r) (Tropic.Step.pow_zero_link Mist.kit r q94 3 rfl) q97 :);
       (Mist.Rule.bridge_pn q94 q2 false q96 (@And.left _ _ (@Mist.Abs.basic K _ v t)) (Tropic.Step.of_zero Mist.kit q94 true q98) :)
     have q101 := Tropic.Step.prod_nz Mist.kit q2 q5 q7 (@Eq.refl ℝ q7) q91 q100
     have q102 := Tropic.Step.of_zero Mist.kit q9 false (Mist.Rule.log_mul _ _ _ rfl q101)
     have q103 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro Mist.kit q39 4 q9 79 rfl rfl) q102
     have q108 := fun (q105 : Tropic.Good Mist.kit false false r) => have q106 := (@Iff.mpr (Tropic.Good Mist.kit false false q94) (Tropic.Good Mist.kit false false r) (Tropic.Step.pow_zero_link Mist.kit r q94 3 rfl) q105 :);
       (Mist.Rule.bridge_pn q94 q2 false q96 (@And.left _ _ (@Mist.Abs.basic K _ v t)) (Tropic.Step.of_zero Mist.kit q94 true q106) :)
     have q111 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) r
     have q113 := fun (q110 : ¬Tropic.Good Mist.kit true false r) => @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q111 hr (Tropic.Step.sign_cover _ _ q110)
     have q114 := Tropic.Step.prod_sign Mist.kit q2 r q24 (@Eq.refl ℝ q24) false false (And.left (@Mist.Abs.basic K qi1 v t)) (Classical.byContradiction q113)
     have q115 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q24 (d x y))) (Tropic.Op.leSub Mist.kit q24 (d x y)) (Step.lower step)
     have q118 := fun (q109 : Tropic.Good Mist.kit false false (d x y)) => have q116 := (Mist.Rule.bridge_nn q24 (d x y) true q115 (Tropic.Step.of_zero Mist.kit (d x y) true q109) :);
       (Tropic.Step.prod_nz Mist.kit q2 r q24 rfl q91 q108 (Tropic.Step.sign_zero _ _ q114 q116) :)
     have q122 := fun (q119 : ¬Tropic.Good Mist.kit true false (d x y)) => have q120 := (Mist.Rule.bridge_nn q24 (d x y) true q115 (Tropic.Step.sign_cover _ _ q119) :);
       (Tropic.Step.prod_nz Mist.kit q2 r q24 rfl q91 q108 (Tropic.Step.sign_zero _ _ q114 q120) :)
     have q123 := Tropic.Step.prod_sign _ _ _ q27 rfl _ _ (Classical.byContradiction q113) (Classical.byContradiction q122)
     have q125 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (W x)
     have q127 := fun (q124 : ¬Tropic.Good Mist.kit true false (W x)) => @Iff.mp (0 < W x) (¬Tropic.Good Mist.kit true true (W x)) q125 wx (Tropic.Step.sign_cover _ _ q124)
     have q128 := Tropic.Step.prod_sign _ q4 _ q30 rfl false _ (@And.left _ _ (@Mist.Abs.basic K _ v _)) (Classical.byContradiction q127)
     have q131 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q27 q36)) (Tropic.Op.leSub Mist.kit q27 q36) hik
     have q134 := fun (q104 : Tropic.Good Mist.kit false false q3) => have q129 := (Tropic.Step.prod_sign _ _ _ q33 rfl _ _ (Tropic.Step.of_zero Mist.kit q3 true q104) (Classical.byContradiction q127) :);
       have q130 := (Tropic.Step.prod_sign _ _ _ _ rfl false true q128 q129 :); have q132 := (Tropic.Step.sign_zero _ _ q123 (Mist.Rule.bridge_nn q27 q36 true q131 q130) :); (Tropic.Step.prod_nz Mist.kit r (d x y) q27 rfl q108 q118 q132 :)
     have q137 := Tropic.Step.prod_sign Mist.kit q3 (W x) q33 (@Eq.refl ℝ q33) false false (And.left (@Mist.Abs.basic K qi1 v c)) (Classical.byContradiction q127)
     have q141 := fun (q135 : Tropic.Good Mist.kit false false q4) => have q136 := (Tropic.Step.prod_sign _ _ _ q30 rfl _ _ (Tropic.Step.of_zero Mist.kit q4 true q135) (Classical.byContradiction q127) :);
       have q138 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q136 q137 :); have q139 := (Tropic.Step.sign_zero _ _ q123 (Mist.Rule.bridge_nn q27 q36 true q131 q138) :); (Tropic.Step.prod_nz Mist.kit r (d x y) q27 rfl q108 q118 q139 :)
     have q142 := Tropic.Step.prod_nz Mist.kit q3 q4 q12 rfl q134 q141
     have q143 := Tropic.Step.of_zero Mist.kit q14 true (Mist.Rule.log_mul _ _ _ rfl q142)
     have q144 := Tropic.Lin.ofGood Mist.kit q39 true q22 true q14 (Tropic.Pack.spot (Nat.pow 79 9)) (Tropic.spot_intro Mist.kit q39 9 q14 79 rfl rfl) q143
     have q145 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 79 4)) q103 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 9))) q144
     have q148 := fun (q146 : Tropic.Good Mist.kit false false (W x)) => @Iff.mp (0 < W x) (¬Tropic.Good Mist.kit true true (W x)) q125 wx (Tropic.Step.of_zero Mist.kit (W x) true q146)
     have q149 := Tropic.Step.prod_nz Mist.kit (W x) (W x) q16 rfl q148 q148
     have q150 := Tropic.Step.of_zero Mist.kit q18 true (Mist.Rule.log_mul _ _ _ rfl q149)
     have q151 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro Mist.kit q39 13 q18 79 rfl rfl) q150
     have q152 := Tropic.Step.prod_nz Mist.kit q12 q16 q19 (@Eq.refl ℝ q19) q142 q149
     have q153 := Tropic.Step.of_zero Mist.kit q21 true (Mist.Rule.log_mul _ _ _ rfl q152)
     have q154 := Tropic.Lin.ofGood Mist.kit q39 true q22 true q21 (Tropic.Pack.spot (Nat.pow 79 16)) (Tropic.spot_intro Mist.kit q39 16 q21 79 rfl rfl) q153
     have q155 := Tropic.Step.prod_nz Mist.kit q2 r q24 rfl q91 q108
     have q156 := Tropic.Step.of_zero Mist.kit q26 true (Mist.Rule.log_mul _ _ _ rfl q155)
     have q157 := Tropic.Lin.ofGood Mist.kit q39 true q22 true q26 (Tropic.Pack.spot (Nat.pow 79 20)) (Tropic.spot_intro Mist.kit q39 20 q26 79 rfl rfl) q156
     have q158 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 16))) q154 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 20))) q157
     have q159 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 13))) q151 _ q158
     have q160 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q87 _ q145) _ q159
     have q163 := fun (q161 : Tropic.Good Mist.kit true true q24) => Tropic.Step.prod_nz Mist.kit q2 r q24 rfl q91 q108 (Tropic.Step.sign_zero _ _ q114 q161)
     have q164 := Tropic.spot_intro Mist.kit q39 22 (Tropic.Op.sub Mist.kit q25 (Real.log (d x y))) 79 rfl rfl
     have q165 := Tropic.Lin.ofGood _ _ true q22 true _ _ q164 (Mist.Rule.bridge_lr q24 (d x y) false q115 q163)
     have q166 := Tropic.Step.prod_nz Mist.kit r (d x y) q27 rfl q108 q118
     have q167 := Tropic.Step.of_zero Mist.kit q29 true (Mist.Rule.log_mul _ _ _ rfl q166)
     have q168 := Tropic.Lin.ofGood Mist.kit q39 true q22 true q29 (Tropic.Pack.spot (Nat.pow 79 25)) (Tropic.spot_intro Mist.kit q39 25 q29 79 rfl rfl) q167
     have q169 := Tropic.Step.prod_nz Mist.kit q4 (W x) q30 rfl q141 q148
     have q170 := Tropic.Step.of_zero Mist.kit q32 false (Mist.Rule.log_mul _ _ _ rfl q169)
     have q171 := Tropic.Lin.ofGood Mist.kit q39 true q22 false q32 (Tropic.Pack.spot (Nat.pow 79 28)) (Tropic.spot_intro Mist.kit q39 28 q32 79 rfl rfl) q170
     have q172 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 25))) q168 (Tropic.Pack.spot (Nat.pow 79 28)) q171
     have q173 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 22))) q165 _ q172
     have q174 := Tropic.Step.prod_nz Mist.kit q3 (W x) q33 rfl q134 q148
     have q175 := Tropic.Step.of_zero Mist.kit q34 false (Mist.Rule.log_mul _ _ _ rfl q174)
     have q176 := Tropic.Lin.ofGood Mist.kit q39 true q22 false q34 (Tropic.Pack.spot (Nat.pow 79 31)) (Tropic.spot_intro Mist.kit q39 31 q34 79 rfl rfl) q175
     have q177 := Tropic.Step.prod_nz Mist.kit q30 q33 q36 (@Eq.refl ℝ q36) q169 q174
     have q178 := Tropic.Step.of_zero Mist.kit q38 false (Mist.Rule.log_mul _ _ _ rfl q177)
     have q179 := Tropic.Lin.ofGood Mist.kit q39 true q22 false q38 (Tropic.Pack.spot (Nat.pow 79 34)) (Tropic.spot_intro Mist.kit q39 34 q38 79 rfl rfl) q178
     have q182 := fun (q180 : Tropic.Good Mist.kit true true q27) => Tropic.Step.prod_nz Mist.kit r (d x y) q27 rfl q108 q118 (Tropic.Step.sign_zero _ _ q123 q180)
     have q183 := Tropic.Lin.ofGood _ _ true q22 true _ _ q83 (Mist.Rule.bridge_lr q27 q36 false q131 q182)
     have q184 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 79 34)) q179 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 36))) q183
     have q185 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 79 31)) q176 _ q184
     have q186 := Tropic.Lin.plus _ _ _ _ _ q160 _ (Tropic.Lin.plus _ _ _ _ _ q173 _ q185)
     let q188 : ℝ := Tropic.Op.sub Mist.kit q7 q19
     have q192 := Tropic.Step.prod_sign Mist.kit q3 q4 q12 rfl false false (And.left (@Mist.Abs.basic K qi1 v c)) (@And.left _ _ (@Mist.Abs.basic K _ v _))
     have q193 := Tropic.Step.prod_sign _ _ _ _ rfl false false q192 (Tropic.Step.square Mist.kit (W x) q16 rfl)
     have q195 := fun (q191 : Tropic.Good Mist.kit true true q19) => Tropic.Step.prod_nz _ _ _ _ rfl q142 q149 (Tropic.Step.sign_zero _ _ q193 q191)
     have q197 := fun (q1 : (¬q2 * r ^ 2 ≤ q3 * q4 * (W x * W x) :)) => have q190 := (fun (q187 : Tropic.Good Mist.kit true true q188) => have q189 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q188)
       (Tropic.Op.leSub Mist.kit q7 q19) q187 :); (q1 q189 :) :); (Tropic.Lin.finish Mist.kit q39 true q22 true (Tropic.Pack.spot (Nat.pow 79 18)) (@Tropic.spot_intro _ _ 18 _ 79 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                     (Nat.pow 79 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 79 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 2))
                                                                     (Tropic.Pack.spot (Nat.pow 79 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 79 4)) (Tropic.Pack.spot (Nat.pow 79 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 3))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 6)) (Tropic.Pack.spot (Nat.pow 79 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 8)))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 9)) (Tropic.Pack.spot (Nat.pow 79 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 8)))))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 11)) (Tropic.Pack.spot (Nat.pow 79 11)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 13)) (Tropic.Pack.spot
                                                                     (Nat.pow 79 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 10))
                                                                     (Tropic.Pack.spot (Nat.pow 79 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 15))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 79 16)) (Tropic.Pack.spot (Nat.pow 79 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 18)) (Tropic.Pack.spot (Nat.pow 79 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 5))))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 2)) (Tropic.Pack.spot (Nat.pow 79 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 19)))))))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 20)) (Tropic.Pack.spot (Nat.pow 79 21)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 22)) (Tropic.Pack.spot (Nat.pow 79 23)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 1))
                                                                     (Tropic.Pack.spot (Nat.pow 79 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 79 25)) (Tropic.Pack.spot (Nat.pow 79 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 24)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 79 7)) (Tropic.Pack.spot (Nat.pow 79 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 27))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 28)) (Tropic.Pack.spot (Nat.pow 79 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 27)))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 6)) (Tropic.Pack.spot (Nat.pow 79 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 79 30)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 31)) (Tropic.Pack.spot (Nat.pow 79 32))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 79 30))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 29)) (Tropic.Pack.spot (Nat.pow 79 32)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 33)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 34))
                                                                     (Tropic.Pack.spot (Nat.pow 79 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 33))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 36))
                                                                     (Tropic.Pack.spot (Nat.pow 79 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 26))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 4)) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 79 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 79 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 20)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 22)))
                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 25))) (Tropic.Pack.spot (Nat.pow 79 28)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 31))
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 79 34)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 79 36))))))) q186 0 (@Tropic.checked _ q39 _ 79 rfl rfl)
                                                                     (Mist.Rule.bridge_s q7 q19 false q190 q195) :)
     exact Classical.byContradiction q197)
  rw [show c * (g i x * g k y - g k x * g i y) =
    g i x * err k - g k x * err i + t * (g i x * L (g k) - g k x * L (g i)) by
      unfold err; ring] at big
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := g i x * DFunLike.coe L (g k) - g k x * DFunLike.coe L (g i)
   let q3 := DFunLike.coe v q2
   let q4 := g i x * err k - g k x * err i
   let q5 := t * q2
   let q6 := DFunLike.coe v (q4 + q5)
   let q7 := Real.log q6
   let q8 : ℝ := Tropic.Op.pow Mist.kit (W x) 2
   let q9 := Real.log q8
   let q10 : ℝ := Tropic.Op.add Mist.kit q7 q9
   let q11 : ℝ := Tropic.Op.mul Mist.kit q6 q8
   let q12 := Real.log q11
   let q13 := DFunLike.coe v t
   let q14 : ℝ := Tropic.Op.pow Mist.kit r 2
   let q15 : ℝ := Tropic.Op.mul Mist.kit q13 q14
   let q16 := Real.log q15
   let q17 := DFunLike.coe v (g i x * err k)
   let q18 := Real.log q17
   let q19 : ℝ := Tropic.Op.add Mist.kit q18 q9
   let q20 : ℝ := Tropic.Op.mul Mist.kit q17 q8
   let q21 := Real.log q20
   let q22 : ℝ := Tropic.Op.sub Mist.kit q19 q21
   let q23 : ℝ := Tropic.Op.sub Mist.kit q16 q21
   let q24 := DFunLike.coe v q4
   let q25 := Real.log q24
   let q26 := Real.log q3
   let q27 : ℝ := Tropic.Op.add Mist.kit q26 q9
   let q28 : ℝ := Tropic.Op.mul Mist.kit q3 q8
   let q29 := Real.log q28
   let q30 : ℝ := Tropic.Op.sub Mist.kit q27 q29
   let q31 := Real.log q14
   let q32 : ℝ := Tropic.Op.sub Mist.kit q31 q29
   let q33 : ℝ := Tropic.Op.add Mist.kit (Real.log q13) q31
   let q34 : ℝ := Tropic.Op.sub Mist.kit q33 q16
   let q35 := DFunLike.coe v q5
   let q36 := Real.log q35
   let q37 : ℝ := Tropic.Op.sub Mist.kit q36 q7
   let q38 : ℝ := Tropic.Op.mul Mist.kit q13 q3
   let q39 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q13) q26) (Real.log q38)
   let q40 := DFunLike.coe v (g k x * err i)
   let q41 := Real.log q40
   let q42 : ℝ := Tropic.Op.add Mist.kit q41 q9
   let q43 : ℝ := Tropic.Op.mul Mist.kit q40 q8
   let q44 := Real.log q43
   let q45 : ℝ := Tropic.Op.sub Mist.kit q42 q44
   let q46 : ℝ := Tropic.Op.sub Mist.kit q16 q44
   let q47 : ℝ := Tropic.Op.sub Mist.kit q41 q25
   let q48 : (Tropic.Basis Mist.kit) := { base := 43, env := Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q7) fun h => q9) (Tropic.fork Mist.kit 2
                                            (fun h => q10) fun h => Tropic.Op.sub Mist.kit q10 q12)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q12) fun h => Tropic.Op.sub Mist.kit q16 q12) (Tropic.fork Mist.kit 6 (fun h =>
                                            q16) fun h => q18))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q19) fun h => q22) (Tropic.fork Mist.kit 10 (fun h => q21) fun h => q23))
                                            (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit q7 q25) fun h => q25) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit q25 q18) (Tropic.fork Mist.kit 15
                                            (fun h => q26) fun h => q27))))) (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 17 (fun h => q30) fun h => q29) (Tropic.fork Mist.kit 19 (fun h =>
     q32) fun h => q31)) (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 21 (fun h => Real.log q13) fun h => q33) (Tropic.fork Mist.kit 23 (fun h => q34) (Tropic.fork Mist.kit 24 (fun h => q37) fun h => q36)))) (Tropic.fork Mist.kit 29
     (Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 26 (fun h => Tropic.Op.add Mist.kit (Real.log q13) q26) fun h => q39) (Tropic.fork Mist.kit 28 (fun h => Real.log q38) fun h => q41)) (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30
     (fun h => q42) fun h => q45) (Tropic.fork Mist.kit 32 (fun h => q44) (Tropic.fork Mist.kit 33 (fun h => q46) fun h => q47))))) }
   have q49 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q48 0 q7 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q48 1 q9 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q48 2 q10 43 rfl rfl) (@Eq.refl ℝ q10)
   have q50 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q48 3 _ 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q48 4 q12 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q48 2 q10 43 rfl rfl) (Tropic.Op.subRow Mist.kit q10 q12)
   have q51 := Tropic.Lin.rzPlus _ _ _ q49 _ (Tropic.Lin.rzNeg _ _ _ q50)
   have q52 := Tropic.spot_intro Mist.kit q48 5 (Tropic.Op.sub Mist.kit q16 q12) 43 rfl rfl
   have q53 := Tropic.Lin.radd _ _ _ _ q52 _ _ (Tropic.spot_intro Mist.kit q48 4 q12 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q48 6 q16 43 rfl rfl) (Tropic.Op.subRow Mist.kit q16 q12)
   have q54 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q48 7 q18 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q48 1 q9 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q48 8 q19 43 rfl rfl) rfl
   have q55 := Tropic.Lin.rzPlus _ _ _ q53 _ (Tropic.Lin.rzNeg _ _ _ q54)
   have q56 := Tropic.Lin.radd Mist.kit q48 q22 (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.spot_intro Mist.kit q48 9 q22 43 rfl rfl) q21 (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.spot_intro Mist.kit q48 10 q21 43 rfl rfl) q19
     (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.spot_intro Mist.kit q48 8 q19 43 rfl rfl) (Tropic.Op.subRow Mist.kit q19 q21)
   have q57 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q48 11 q23 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q48 10 q21 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q48 6 q16 43 rfl rfl) (Tropic.Op.subRow Mist.kit q16 q21)
   have q58 := Tropic.Lin.rzPlus _ _ _ q56 _ (Tropic.Lin.rzNeg _ _ _ q57)
   have q59 := Tropic.spot_intro Mist.kit q48 12 (Tropic.Op.sub Mist.kit q7 q25) 43 rfl rfl
   have q60 := Tropic.Lin.radd _ _ _ _ q59 _ _ (Tropic.spot_intro Mist.kit q48 13 q25 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q48 0 q7 43 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q25)
   have q61 := Tropic.spot_intro Mist.kit q48 14 (Tropic.Op.sub Mist.kit q25 q18) 43 rfl rfl
   have q62 := Tropic.Lin.radd _ _ _ _ q61 _ _ (Tropic.spot_intro Mist.kit q48 7 q18 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q48 13 q25 43 rfl rfl) (Tropic.Op.subRow Mist.kit q25 q18)
   have q63 := Tropic.Lin.rzPlus _ _ _ q58 _ (Tropic.Lin.rzPlus _ _ _ q60 _ q62)
   have q64 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q51 _ q55) _ q63
   have q67 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q13
   have q69 := fun (q66 : Tropic.Good Mist.kit false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good Mist.kit true true q13) q67 ht (Tropic.Step.of_zero Mist.kit q13 true q66)
   let q72 : ℝ := Tropic.Op.sub Mist.kit q14 q28
   have q75 := Tropic.Step.prod_sign Mist.kit q3 q8 q28 rfl false false (@And.left _ _ (@Mist.Abs.basic K _ v q2)) (Tropic.Step.pow_even Mist.kit (W x) q8 1 rfl)
   have q84 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q15 q11)) (Tropic.Op.leSub Mist.kit q15 q11) big
   have q89 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (W x)
   have q90 := Tropic.Step.pow_zero_link Mist.kit (W x) q8 1 rfl
   have q93 := fun (q88 : Tropic.Good Mist.kit false false q8) => have q91 := (@Iff.mp (Tropic.Good Mist.kit false false q8) (Tropic.Good Mist.kit false false (W x)) q90 q88 :);
     (@Iff.mp (0 < W x) (¬Tropic.Good Mist.kit true true (W x)) q89 wx (Tropic.Step.of_zero Mist.kit (W x) true q91) :)
   have q105 := Tropic.Lin.radd Mist.kit q48 q30 (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.spot_intro Mist.kit q48 17 q30 43 rfl rfl) q29 (Tropic.Pack.spot (Nat.pow 43 18)) (Tropic.spot_intro Mist.kit q48 18 q29 43 rfl rfl) q27
     (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.spot_intro Mist.kit q48 16 q27 43 rfl rfl) (Tropic.Op.subRow Mist.kit q27 q29)
   have q106 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q48 19 q32 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q48 18 q29 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q48 20 q31 43 rfl rfl) (Tropic.Op.subRow Mist.kit q31 q29)
   have q107 := Tropic.Lin.rzPlus _ _ _ q105 _ (Tropic.Lin.rzNeg _ _ _ q106)
   have q108 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q48 _ (@Tropic.Lin.radd _ q48 q26 _ (@Tropic.spot_intro _ q48 15 q26 43 rfl rfl) q9 _ (Tropic.spot_intro Mist.kit q48 1 q9 43 rfl rfl) q27 _
     (@Tropic.spot_intro _ q48 16 q27 43 rfl rfl) rfl)) _ q107
   have q109 := Tropic.spot_intro Mist.kit q48 21 (Real.log q13) 43 rfl rfl
   have q110 := Tropic.Lin.radd _ _ _ _ q109 _ _ (Tropic.spot_intro Mist.kit q48 20 q31 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q48 22 q33 43 rfl rfl) rfl
   have q111 := Tropic.Lin.radd Mist.kit q48 q34 (Tropic.Pack.spot (Nat.pow 43 23)) (Tropic.spot_intro Mist.kit q48 23 q34 43 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro Mist.kit q48 6 q16 43 rfl rfl) q33
     (Tropic.Pack.spot (Nat.pow 43 22)) (Tropic.spot_intro Mist.kit q48 22 q33 43 rfl rfl) (Tropic.Op.subRow Mist.kit q33 q16)
   have q112 := Tropic.Lin.rzPlus Mist.kit q48 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 23)) (Tropic.Pack.spot (Nat.pow 43 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22)))) q111 (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) q49
   have q113 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q110) _ q112
   have q114 := Tropic.Lin.radd Mist.kit q48 q37 (Tropic.Pack.spot (Nat.pow 43 24)) (Tropic.spot_intro Mist.kit q48 24 q37 43 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.spot_intro Mist.kit q48 0 q7 43 rfl rfl) q36
     (Tropic.Pack.spot (Nat.pow 43 25)) (Tropic.spot_intro Mist.kit q48 25 q36 43 rfl rfl) (Tropic.Op.subRow Mist.kit q36 q7)
   have q115 := Tropic.Lin.rzNeg Mist.kit q48 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 24)) (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 25)))) q114
   have q116 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q50) _ (Tropic.Lin.rzPlus _ _ _ q53 _ q115)
   have q117 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q48 q36 _ (Tropic.spot_intro Mist.kit q48 25 q36 43 rfl rfl) _ _ (@Tropic.spot_intro _ q48 28 _ 43 rfl rfl) (@Mist.Rule.eq_log q35 q38 (@Mist.Abs.mul K _ v t q2)))
   have q118 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q48 _ (@Tropic.Lin.radd _ q48 q39 _ (@Tropic.spot_intro _ q48 27 q39 43 rfl rfl) _ _ (@Tropic.spot_intro _ q48 28 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ q48 26 _ 43 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ q117
   have q119 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q48 _ _ q109 q26 _ (@Tropic.spot_intro _ q48 15 q26 43 rfl rfl) _ _ (@Tropic.spot_intro _ q48 26 _ 43 rfl rfl) rfl) _ q118
   have q120 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q108 _ q113) _ (Tropic.Lin.rzPlus _ _ _ q116 _ q119)
   have q128 := Mist.Rule.eq_sign _ _ true (@Mist.Abs.mul K qi1 v t q2)
   have q158 := Tropic.Lin.rzPlus _ _ _ q53 _ (@Tropic.Lin.rzNeg _ q48 _ (@Tropic.Lin.radd _ q48 q41 _ (@Tropic.spot_intro _ q48 29 q41 43 rfl rfl) q9 _ (Tropic.spot_intro Mist.kit q48 1 q9 43 rfl rfl) q42 _
     (@Tropic.spot_intro _ q48 30 q42 43 rfl rfl) rfl))
   have q159 := Tropic.Lin.radd Mist.kit q48 q45 (Tropic.Pack.spot (Nat.pow 43 31)) (Tropic.spot_intro Mist.kit q48 31 q45 43 rfl rfl) q44 (Tropic.Pack.spot (Nat.pow 43 32)) (Tropic.spot_intro Mist.kit q48 32 q44 43 rfl rfl) q42
     (Tropic.Pack.spot (Nat.pow 43 30)) (Tropic.spot_intro Mist.kit q48 30 q42 43 rfl rfl) (Tropic.Op.subRow Mist.kit q42 q44)
   have q160 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q48 33 q46 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q48 32 q44 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q48 6 q16 43 rfl rfl) (Tropic.Op.subRow Mist.kit q16 q44)
   have q161 := Tropic.Lin.rzPlus _ _ _ q159 _ (Tropic.Lin.rzNeg _ _ _ q160)
   have q162 := Tropic.Lin.radd Mist.kit q48 q47 (Tropic.Pack.spot (Nat.pow 43 34)) (Tropic.spot_intro Mist.kit q48 34 q47 43 rfl rfl) q25 (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.spot_intro Mist.kit q48 13 q25 43 rfl rfl) q41
     (Tropic.Pack.spot (Nat.pow 43 29)) (Tropic.spot_intro Mist.kit q48 29 q41 43 rfl rfl) (Tropic.Op.subRow Mist.kit q41 q25)
   have q163 := Tropic.Lin.rzNeg Mist.kit q48 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 34)) (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 29)))) q162
   have q164 := Tropic.Lin.rzPlus _ _ _ q161 _ (Tropic.Lin.rzPlus _ _ _ q60 _ q163)
   have q165 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q51 _ q158) _ q164
   let q188 : ℝ := Tropic.Op.sub Mist.kit q15 q43
   have q191 := fun (q187 : Tropic.Good Mist.kit true true q188) => have q189 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q188) (Tropic.Op.leSub Mist.kit q15 q43) q187 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q43 q15) (err_bd i k) q189 :)
   have q193 := Mist.Rule.eq_sign _ _ false (@Mist.Abs.mul K qi1 v (g k x) (err i))
   let q194 : ℝ := Tropic.Op.mul Mist.kit (DFunLike.coe v (g k x)) (DFunLike.coe v (err i))
   have q195 := Tropic.Step.prod_sign Mist.kit (DFunLike.coe v (g k x)) (DFunLike.coe v (err i)) q194 rfl false false (@And.left _ _ (@Mist.Abs.basic K _ v _)) (@And.left _ _ (@Mist.Abs.basic K _ v _))
   have q196 := @Iff.mpr (Tropic.Good Mist.kit true false q40) (Tropic.Good Mist.kit true false q194) q193 q195
   have q197 := Tropic.Step.prod_sign Mist.kit q40 q8 q43 (@Eq.refl ℝ q43) false false q196 (Tropic.Step.pow_even Mist.kit (W x) q8 1 rfl)
   let q216 : ℝ := Tropic.Op.sub Mist.kit q15 q20
   have q219 := fun (q215 : Tropic.Good Mist.kit true true q216) => have q217 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q216) (Tropic.Op.leSub Mist.kit q15 q20) q215 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q20 q15) (err_bd k i) q217 :)
   have q221 := Mist.Rule.eq_sign _ _ false (@Mist.Abs.mul K qi1 v (g i x) (err k))
   let q222 : ℝ := Tropic.Op.mul Mist.kit (DFunLike.coe v (g i x)) (DFunLike.coe v (err k))
   have q223 := Tropic.Step.prod_sign Mist.kit (DFunLike.coe v (g i x)) (DFunLike.coe v (err k)) q222 rfl false false (@And.left _ _ (@Mist.Abs.basic K _ v _)) (@And.left _ _ (@Mist.Abs.basic K _ v _))
   have q224 := @Iff.mpr (Tropic.Good Mist.kit true false q17) (Tropic.Good Mist.kit true false q222) q221 q223
   have q225 := Tropic.Step.prod_sign Mist.kit q17 q8 q20 (@Eq.refl ℝ q20) false false q224 (Tropic.Step.pow_even Mist.kit (W x) q8 1 rfl)
   have q229 := fun (q1 : (¬r ^ 2 ≤ q3 * W x ^ 2 :)) => have q74 := (fun (q71 : Tropic.Good Mist.kit true true q72) => have q73 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q72) (Tropic.Op.leSub Mist.kit q14 q28) q71 :); (q1 q73 :) :);
     have q77 := (fun (q70 : Tropic.Good Mist.kit false false q14) => Mist.Rule.bridge_pn q14 q28 false q74 q75 (Tropic.Step.of_zero Mist.kit q14 true q70) :); have q80 := (fun (q78 : ¬Tropic.Good Mist.kit true false q72) =>
     have q79 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q72) (Tropic.Op.leSub Mist.kit q14 q28) (Tropic.Step.sign_cover _ _ q78) :); (q1 q79 :) :); have q81 := (Mist.Rule.bridge_nn q14 q28 false (Classical.byContradiction q80) q75 :);
     have q82 := (Tropic.Step.prod_sign Mist.kit q13 q14 q15 rfl false false (@And.left _ _ (@Mist.Abs.basic K _ v t)) q81 :); have q87 := (fun (q65 : Tropic.Good Mist.kit false false q6) =>
     have q83 := (Tropic.Step.prod_sign Mist.kit q6 q8 q11 (@Eq.refl ℝ q11) true false (Tropic.Step.of_zero Mist.kit q6 true q65) (Tropic.Step.pow_even Mist.kit (W x) q8 1 rfl) :); have q85 := (Tropic.Step.sign_zero _ _ q82
     (Mist.Rule.bridge_nn q15 q11 true q84 q83) :); (Tropic.Step.prod_nz Mist.kit q13 q14 q15 rfl q69 q77 q85 :) :); have q94 := (Tropic.Step.prod_nz Mist.kit q6 q8 q11 rfl q87 q93 :); have q95 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit q10 q12) false (Mist.Rule.log_mul _ _ _ rfl q94) :); have q96 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro _ q48 3 _ 43 rfl rfl) q95 :); have q99 := (fun
     (q97 : Tropic.Good Mist.kit true true q15) => Tropic.Step.prod_nz Mist.kit q13 q14 q15 rfl q69 q77 (Tropic.Step.sign_zero _ _ q82 q97) :); have q100 := (Tropic.Lin.ofGood _ _ true q23 true _ _ q52
     (Mist.Rule.bridge_lr q15 q11 false q84 q99) :); have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 3)) q96 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))) q100 :); have q102 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q23 _ q64) _ q101 :); have q127 := (fun (q123 : Tropic.Good Mist.kit true true q6) => have q124 := (Tropic.Step.prod_sign Mist.kit q6 q8 q11 (@Eq.refl ℝ q11) true false q123 (Tropic.Step.pow_even Mist.kit
     (W x) q8 1 rfl) :); have q125 := (Tropic.Step.sign_zero _ _ q82 (Mist.Rule.bridge_nn q15 q11 true q84 q124) :); (Tropic.Step.prod_nz Mist.kit q13 q14 q15 rfl q69 q77 q125 :) :);
     have q136 := (Tropic.Step.prod_nz Mist.kit q13 q14 q15 rfl q69 q77 :); have q137 := (Tropic.Step.of_zero Mist.kit q34 true (Mist.Rule.log_mul _ _ _ rfl q136) :); have q138 := (Tropic.Lin.ofGood Mist.kit q48 true q32 true q34
     (Tropic.Pack.spot (Nat.pow 43 23)) (Tropic.spot_intro Mist.kit q48 23 q34 43 rfl rfl) q137 :); have q141 := (Tropic.Lin.ofGood _ _ _ q32 _ _ _ (@Tropic.spot_intro _ q48 3 _ 43 rfl rfl) q95 :);
     have q142 := (Tropic.Lin.ofGood _ _ true q32 true _ _ q52 (Mist.Rule.bridge_lr q15 q11 false q84 q99) :); have q143 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 3)) q141 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 5))) q142 :); have q155 := (fun (q104 : ¬q6 ≤ q24) => have q122 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q35 q6)) (Tropic.Op.eqSub Mist.kit q35 q6) (@Tropic.Op.orElim _ _ (@And.left _ _
     (@Mist.Ultra.add K _ v q4 q5 qi2)) q104) :); have q132 := (fun (q121 : Tropic.Good Mist.kit false false q3) => have q129 := (Tropic.Step.prod_sign Mist.kit q13 q3 q38 (@Eq.refl ℝ q38) false true (And.left (@Mist.Abs.basic K qi1 v t))
     (Tropic.Step.of_zero Mist.kit q3 true q121) :); have q130 := (@Iff.mpr (Tropic.Good Mist.kit true true q35) (Tropic.Good Mist.kit true true q38) q128 q129 :); (Mist.Rule.bridge_np q35 q6 false
     (Tropic.Step.of_zero _ _ false q122) q127 q130 :) :); have q133 := (Tropic.Step.prod_nz Mist.kit q3 q8 q28 rfl q132 q93 :); have q134 := (Tropic.Step.of_zero Mist.kit q30 true (Mist.Rule.log_mul _ _ _ rfl q133) :);
     have q135 := (Tropic.Lin.ofGood _ _ _ q32 _ _ _ (Tropic.spot_intro Mist.kit q48 17 q30 43 rfl rfl) q134 :); have q139 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17))) q135 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 23))) q138 :); have q140 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q32 _ q120) _ q139 :); have q144 := (Tropic.Step.of_zero Mist.kit q37 false (Mist.Rule.bridge_eq _ _ q122) :);
     have q145 := (Tropic.Lin.ofGood Mist.kit q48 true q32 false q37 (Tropic.Pack.spot (Nat.pow 43 24)) (Tropic.spot_intro Mist.kit q48 24 q37 43 rfl rfl) q144 :); have q146 := (Tropic.Step.prod_nz Mist.kit q13 q3 q38 rfl q69 q132 :);
     have q147 := (@Tropic.Step.of_zero.{0} Mist.kit q39 false (Mist.Rule.log_mul _ _ _ (@Eq.refl ℝ q38) q146) :); have q148 := (Tropic.Lin.ofGood Mist.kit q48 true q32 false q39 (Tropic.Pack.spot (Nat.pow 43 27))
     (Tropic.spot_intro Mist.kit q48 27 q39 43 rfl rfl) q147 :); have q149 := (Tropic.Lin.plus Mist.kit q48 true q32 (Tropic.Pack.spot (Nat.pow 43 24)) q145 (Tropic.Pack.spot (Nat.pow 43 27)) q148 :);
     have q150 := (Tropic.Lin.plus _ _ _ _ _ q140 _ (Tropic.Lin.plus _ _ _ _ _ q143 _ q149) :); have q153 := (fun (q151 : Tropic.Good Mist.kit true true q28) => Tropic.Step.prod_nz Mist.kit q3 q8 q28 rfl q132 q93
     (Tropic.Step.sign_zero _ _ q75 q151) :); (Tropic.Lin.finish Mist.kit q48 true q32 true (Tropic.Pack.spot (Nat.pow 43 19)) (Tropic.spot_intro Mist.kit q48 19 q32 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 15)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Pack.spot (Nat.pow 43 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 19)) (Tropic.Pack.spot (Nat.pow 43 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 20))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 21)) (Tropic.Pack.spot
     (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 23)) (Tropic.Pack.spot (Nat.pow 43 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 5)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 24)) (Tropic.Pack.spot (Nat.pow 43 0)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 25))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 21)) (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 26)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 27)) (Tropic.Pack.spot (Nat.pow 43 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 28))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 24)) (Tropic.Pack.spot
     (Nat.pow 43 27))))) q150 0 (@Tropic.checked _ q48 _ 43 rfl rfl) (Mist.Rule.bridge_s q14 q28 false q74 q153) :) :); have q156 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q24))
     (Tropic.Op.leSub Mist.kit q6 q24) (Classical.byContradiction q155) :); have q166 := (Tropic.Lin.ofGood _ _ _ q46 _ _ _ (@Tropic.spot_intro _ q48 3 _ 43 rfl rfl) q95 :); have q167 := (Tropic.Lin.ofGood _ _ true q46 true _ _ q52
     (Mist.Rule.bridge_lr q15 q11 false q84 q99) :); have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 3)) q166 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))) q167 :); have q169 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q46 _ q165) _ q168 :); have q176 := (fun (q172 : Tropic.Good Mist.kit true true q24) => have q173 := (Tropic.Step.prod_sign Mist.kit q6 q8 q11 rfl true false (Mist.Rule.bridge_nn q6 q24 true q156 q172)
     (Tropic.Step.pow_even Mist.kit (W x) q8 1 rfl) :); have q174 := (Tropic.Step.sign_zero _ _ q82 (Mist.Rule.bridge_nn q15 q11 true q84 q173) :); (Tropic.Step.prod_nz Mist.kit q13 q14 q15 rfl q69 q77 q174 :) :);
     have q184 := (Tropic.Lin.ofGood _ _ true q46 true _ _ q59 (Mist.Rule.bridge_lr q6 q24 false q156 q127) :); have q201 := (fun (q157 : ¬q24 ≤ q17) => have q171 := (@Iff.mp _ (Tropic.Good Mist.kit false false
     (Tropic.Op.sub Mist.kit q40 q24)) (Tropic.Op.eqSub Mist.kit q40 q24) (@Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.sub K _ v _ _ qi2)) q157) :); have q178 := (fun (q170 : Tropic.Good Mist.kit false false q40) =>
     Mist.Rule.bridge_np q40 q24 false (Tropic.Step.of_zero _ _ false q171) q176 (Tropic.Step.of_zero Mist.kit q40 true q170) :); have q179 := (Tropic.Step.prod_nz Mist.kit q40 q8 q43 rfl q178 q93 :);
     have q180 := (Tropic.Step.of_zero Mist.kit q45 true (Mist.Rule.log_mul _ _ _ rfl q179) :); have q181 := (Tropic.Lin.ofGood _ _ _ q46 _ _ _ (Tropic.spot_intro Mist.kit q48 31 q45 43 rfl rfl) q180 :);
     have q182 := (Tropic.Step.of_zero Mist.kit q47 false (Mist.Rule.bridge_eq _ _ q171) :); have q183 := (Tropic.Lin.ofGood Mist.kit q48 true q46 false q47 (Tropic.Pack.spot (Nat.pow 43 34))
     (Tropic.spot_intro Mist.kit q48 34 q47 43 rfl rfl) q182 :); have q185 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))) q184 (Tropic.Pack.spot (Nat.pow 43 34)) q183 :);
     have q186 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 31))) q181 _ q185 :); have q199 := (fun (q192 : Tropic.Good Mist.kit true true q43) => Tropic.Step.prod_nz Mist.kit q40 q8 q43 rfl q178 q93
     (Tropic.Step.sign_zero _ _ q197 q192) :); (Tropic.Lin.finish Mist.kit q48 true q46 true (Tropic.Pack.spot (Nat.pow 43 33)) (Tropic.spot_intro Mist.kit q48 33 q46 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5))
     (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 29)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 30))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 31)) (Tropic.Pack.spot (Nat.pow 43 32))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 30)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 33)) (Tropic.Pack.spot (Nat.pow 43 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 34))
     (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 29)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 31))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.spot (Nat.pow 43 34))))) (Tropic.Lin.plus _ _ _ _ _ q169 _ q186) 0
     (@Tropic.checked _ q48 _ 43 rfl rfl) (Mist.Rule.bridge_s q15 q43 false q191 q199) :) :); have q202 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q24 q17)) (Tropic.Op.leSub Mist.kit q24 q17)
     (Classical.byContradiction q201) :); have q207 := (fun (q103 : Tropic.Good Mist.kit false false q17) => have q203 := (Mist.Rule.bridge_nn q24 q17 true q202 (Tropic.Step.of_zero Mist.kit q17 true q103) :);
     have q204 := (Tropic.Step.prod_sign Mist.kit q6 q8 q11 rfl true false (Mist.Rule.bridge_nn q6 q24 true q156 q203) (Tropic.Step.pow_even Mist.kit (W x) q8 1 rfl) :); have q205 := (Tropic.Step.sign_zero _ _ q82
     (Mist.Rule.bridge_nn q15 q11 true q84 q204) :); (Tropic.Step.prod_nz Mist.kit q13 q14 q15 rfl q69 q77 q205 :) :); have q208 := (Tropic.Step.prod_nz Mist.kit q17 q8 q20 rfl q207 q93 :);
     have q209 := (Tropic.Step.of_zero Mist.kit q22 true (Mist.Rule.log_mul _ _ _ rfl q208) :); have q210 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro Mist.kit q48 9 q22 43 rfl rfl) q209 :);
     have q211 := (Tropic.Lin.ofGood _ _ true q23 true _ _ q59 (Mist.Rule.bridge_lr q6 q24 false q156 q127) :); have q212 := (Tropic.Lin.ofGood _ _ true q23 true _ _ q61 (Mist.Rule.bridge_lr q24 q17 false q202 q176) :);
     have q213 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))) q211 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14))) q212 :); have q214 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 9))) q210 _ q213 :); have q227 := (fun (q220 : Tropic.Good Mist.kit true true q20) => Tropic.Step.prod_nz Mist.kit q17 q8 q20 rfl q207 q93 (Tropic.Step.sign_zero _ _ q225 q220) :);
     (Tropic.Lin.finish Mist.kit q48 true q23 true (Tropic.Pack.spot (Nat.pow 43 11)) (@Tropic.spot_intro _ _ 11 _ 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3))
        (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 43 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8)))))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8)))) (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 43 12)) (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 7))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 43 13))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9)))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14)))))) (Tropic.Lin.plus _ _ _ _ _ q102 _ q214) 0 (@Tropic.checked _ q48 _ 43 rfl rfl)
        (Mist.Rule.bridge_s q15 q20 false q219 q227) :)
   exact Classical.byContradiction q229)

include robust

set_option maxHeartbeats 4000000 in
/-- Quantitative transversality from robust Bertini. -/
lemma sharp (x : X) (L : (X → K) →ₗ[K] K) (hL : L ∈ test x) :
    ∃ j, r ^ 4 < max (v (h j x) * W x) (v (L (h j)) * W x) := by
  by_contra! he
  obtain ⟨i, k, hminor⟩ := cov.minor wide x L hL
  let D := g i x * L (g k) - g k x * L (g i)
  change r ^ 2 ≤ v D * W x ^ 2 at hminor
  have hr := cov.pos
  have hs := cov.small
  have wx := cov.weight_pos x
  have hD : D ≠ 0 := (v.pos_iff).mp (by (set_option backward.isDefEq.respectTransparency false in
                                         rename_i qi1 _
                                         have q2 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (DFunLike.coe v D)
                                         have q4 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) r
                                         have q5 := Tropic.Step.pow_zero_link Mist.kit r (Tropic.Op.pow Mist.kit r 2) 1 rfl
                                         have q6 := Tropic.Step.pow_even Mist.kit r (Tropic.Op.pow Mist.kit r 2) 1 rfl
                                         have q7 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Op.pow Mist.kit r 2) (Tropic.Op.mul Mist.kit (DFunLike.coe v D) (Tropic.Op.pow Mist.kit (W x) 2))))
                                           (@Tropic.Op.leSub _ _ _) hminor
                                         have q8 := Tropic.Step.pow_even Mist.kit (W x) (Tropic.Op.pow Mist.kit (W x) 2) 1 rfl
                                         have q13 := fun (q3 : Tropic.Good Mist.kit true true (DFunLike.coe v D)) => have q9 := (Tropic.Step.prod_sign _ _ (Tropic.Op.pow Mist.kit (W x) 2) (Tropic.Op.mul Mist.kit (DFunLike.coe v D)
                                           (Tropic.Op.pow Mist.kit (W x) 2)) rfl _ false q3 q8 :); have q10 := (Mist.Rule.bridge_nn (Tropic.Op.pow Mist.kit r 2) (Tropic.Op.mul Mist.kit (DFunLike.coe v D) (Tropic.Op.pow Mist.kit
                                           (W x) 2)) true q7 q9 :); have q11 := (@Iff.mp (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit r 2)) (Tropic.Good Mist.kit false false r) q5 (Tropic.Step.sign_zero _ _ q6 q10) :);
                                           (@Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q4 hr (Tropic.Step.of_zero Mist.kit r true q11) :)
                                         have q14 := @Iff.mpr (0 < DFunLike.coe v D) (¬Tropic.Good Mist.kit true true (DFunLike.coe v D)) q2 q13
                                         exact Classical.byContradiction (fun (q1 : ¬0 < DFunLike.coe v D) => q1 q14)))
  let c u j := (g u x * L (h j) - h j x * L (g u)) / D
  have small (u j) : v (c u j) < 1 := by
    unfold c
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 := g u x * DFunLike.coe L (h j) - h j x * DFunLike.coe L (g u)
     let q3 := DFunLike.coe v (q2 / D)
     let q4 := Tropic.Step.one Mist.kit
     let q5 := Real.log q3
     let q6 := DFunLike.coe v (h j x)
     let q7 := Real.log q6
     let q8 := Tropic.Op.add Mist.kit q7 (Real.log (W x))
     let q9 := Tropic.Op.mul Mist.kit q6 (W x)
     let q10 := Real.log q9
     let q11 := DFunLike.coe v (DFunLike.coe L (h j))
     let q12 := Tropic.Op.mul Mist.kit q11 (W x)
     let q13 := Tropic.Op.sup Mist.kit q9 q12
     let q14 := Real.log q13
     let q15 := Tropic.Op.pow Mist.kit r 4
     let q16 := DFunLike.coe v (DFunLike.coe L (g u))
     let q17 := Real.log q16
     let q18 := Tropic.Op.add Mist.kit q17 (Real.log (W x))
     let q19 := Tropic.Op.mul Mist.kit q16 (W x)
     let q20 := Real.log q19
     let q21 := Tropic.Op.sub Mist.kit q18 q20
     let q22 := Tropic.Op.inv Mist.kit r
     let q23 := Tropic.Op.add Mist.kit (Real.log q4) (Real.log q22)
     let q24 := Tropic.Op.div Mist.kit q4 r
     let q25 := Real.log q24
     let q26 := Tropic.Op.sub Mist.kit q23 q25
     let q27 := Tropic.Op.pow Mist.kit r 2
     let q28 := Tropic.Op.pow Mist.kit (W x) 2
     let q29 := DFunLike.coe v D
     let q30 := Tropic.Op.add Mist.kit (Real.log q29) (Real.log q28)
     let q31 := Tropic.Op.mul Mist.kit q29 q28
     let q32 := Real.log q31
     let q33 := Tropic.Op.sub Mist.kit q30 q32
     let q34 := Tropic.Op.sub Mist.kit (Real.log q4) (Real.log r)
     let q35 := Tropic.Op.inv Mist.kit q29
     let q36 := DFunLike.coe v q2
     let q37 := Real.log q36
     let q38 := Tropic.Op.div Mist.kit q36 q29
     let q39 := DFunLike.coe v (h j x * DFunLike.coe L (g u))
     let q40 := Real.log q39
     let q41 := Tropic.Op.sub Mist.kit q40 q37
     let q42 := Tropic.Op.mul Mist.kit q6 q16
     let q43 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 q17) (Real.log q42)
     let q44 := Tropic.Op.add Mist.kit (Real.log q11) (Real.log (W x))
     let q45 := Real.log q12
     let q46 := Tropic.Op.sub Mist.kit q44 q45
     let q47 := Tropic.Op.sub Mist.kit q14 q45
     let q48 := DFunLike.coe v (g u x)
     let q49 := Tropic.Op.add Mist.kit (Real.log q48) (Real.log (W x))
     let q50 := Tropic.Op.mul Mist.kit q48 (W x)
     let q51 := Real.log q50
     let q52 := Tropic.Op.sub Mist.kit q49 q51
     let q53 := DFunLike.coe v (g u x * DFunLike.coe L (h j))
     let q54 := Real.log q53
     let q55 := Tropic.Op.mul Mist.kit q48 q11
     let q56 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q48) (Real.log q11)) (Real.log q55)
     let q57 : (Tropic.Basis Mist.kit) := { base := 95, env := Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) q5)
                                              (Tropic.fork Mist.kit 1 (fun h => q5) fun h => Real.log q4)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => q7) fun h => Real.log (W x)) (Tropic.fork Mist.kit 5 (fun h => q8) fun h =>
                                              Tropic.Op.sub Mist.kit q8 q10))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => q10) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit q14 q10) fun h => q14))
                                              (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q15) fun h => Real.log r) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit q14 (Real.log q15)) fun h => q17))))
                                              (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 14 (fun h => q18) (Tropic.fork Mist.kit 15 (fun h => q21) fun h => q20)) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 17
                                              (fun h => Real.log q22) fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 19 (fun h => q23) fun h => q26))) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 21 (fun h => q25)
                                              (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit q20 q25) fun h => Real.log q27)) (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => Real.log q28) fun h => Real.log q29)
                                              (Tropic.fork Mist.kit 26 (fun h => q30) fun h => q33))))) (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (fun h => q32)
       (Tropic.fork Mist.kit 29 (fun h => Tropic.Op.sub Mist.kit (Real.log q27) q32) fun h => q34)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Real.log q35) fun h => q37) (Tropic.fork Mist.kit 33 (fun h =>
       Tropic.Op.add Mist.kit q37 (Real.log q35)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q37 (Real.log q35)) (Real.log q38)))) (Tropic.fork Mist.kit 37 (Tropic.fork Mist.kit 35 (fun h => Real.log q38)
       (Tropic.fork Mist.kit 36 (fun h => q41) fun h => q40)) (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.add Mist.kit q7 q17) fun h => q43) (Tropic.fork Mist.kit 40 (fun h => Real.log q42) fun h =>
       Real.log q11)))) (Tropic.fork Mist.kit 48 (Tropic.fork Mist.kit 44 (Tropic.fork Mist.kit 42 (fun h => q44) (Tropic.fork Mist.kit 43 (fun h => q46) fun h => q45)) (Tropic.fork Mist.kit 46 (Tropic.fork Mist.kit 45 (fun h => q47)
       fun h => Real.log q48) (Tropic.fork Mist.kit 47 (fun h => q49) fun h => q52))) (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 49 (fun h => q51) (Tropic.fork Mist.kit 50 (fun h => Tropic.Op.sub Mist.kit q51 (Real.log q4)) fun h =>
       Tropic.Op.sub Mist.kit q37 q54)) (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => q54) fun h => Tropic.Op.add Mist.kit (Real.log q48) (Real.log q11)) (Tropic.fork Mist.kit 54 (fun h => q56) fun h => Real.log q55))))) }
     have q58 := Tropic.spot_intro Mist.kit q57 4 (Real.log (W x)) 95 rfl rfl
     have q59 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q57 3 q7 95 rfl rfl) _ _ q58 _ _ (Tropic.spot_intro Mist.kit q57 5 q8 95 rfl rfl) (@Eq.refl ℝ q8)
     have q60 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q57 6 _ 95 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q57 7 q10 95 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q57 5 q8 95 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q10)
     have q61 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q59) _ q60
     have q62 := Tropic.spot_intro Mist.kit q57 2 (Real.log q4) 95 rfl rfl
     have q63 := Tropic.spot_intro Mist.kit q57 0 (Tropic.Op.sub Mist.kit (Real.log q4) q5) 95 rfl rfl
     have q64 := Tropic.Lin.radd _ _ _ _ q63 _ _ (Tropic.spot_intro Mist.kit q57 1 q5 95 rfl rfl) _ _ q62 (Tropic.Op.subRow Mist.kit (Real.log q4) q5)
     have q65 := Tropic.spot_intro Mist.kit q57 10 (Real.log q15) 95 rfl rfl
     have q66 := Tropic.spot_intro Mist.kit q57 11 (Real.log r) 95 rfl rfl
     have q67 := Tropic.Lin.rscale _ _ _ _ q65 _ _ q66 _ _ (Mist.Rule.log_pow r 4)
     have q68 := Tropic.spot_intro Mist.kit q57 12 (Tropic.Op.sub Mist.kit q14 (Real.log q15)) 95 rfl rfl
     have q69 := Tropic.Lin.radd _ _ _ _ q68 _ _ q65 _ _ (Tropic.spot_intro Mist.kit q57 9 q14 95 rfl rfl) (Tropic.Op.subRow Mist.kit q14 (Real.log q15))
     have q70 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q67) _ q69
     have q71 := Tropic.spot_intro Mist.kit q57 8 (Tropic.Op.sub Mist.kit q14 q10) 95 rfl rfl
     have q72 := Tropic.Lin.radd _ _ _ _ q71 _ _ (Tropic.spot_intro Mist.kit q57 7 q10 95 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q57 9 q14 95 rfl rfl) (Tropic.Op.subRow Mist.kit q14 q10)
     have q73 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q72) _ q70
     have q74 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q64 _ q61) _ q73
     have q75 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q57 15 q21 95 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q57 16 q20 95 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q57 14 q18 95 rfl rfl) (Tropic.Op.subRow Mist.kit q18 q20)
     have q76 := Tropic.Lin.rzPlus _ _ _ q75 _ (@Tropic.Lin.rzNeg _ q57 _ (@Tropic.Lin.radd _ q57 _ _ (@Tropic.spot_intro _ q57 17 _ 95 rfl rfl) _ _ q66 _ _ (@Tropic.spot_intro _ q57 18 _ 95 rfl rfl) (@Mist.Rule.log_inv r)))
     have q77 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q57 _ (@Tropic.Lin.radd _ q57 q17 _ (@Tropic.spot_intro _ q57 13 q17 95 rfl rfl) _ _ q58 q18 _ (@Tropic.spot_intro _ q57 14 q18 95 rfl rfl) rfl)) _ q76
     have q78 := Tropic.spot_intro Mist.kit q57 17 (Real.log q22) 95 rfl rfl
     have q79 := Tropic.Lin.radd _ _ _ _ q62 _ _ q78 _ _ (Tropic.spot_intro Mist.kit q57 19 q23 95 rfl rfl) rfl
     have q80 := Tropic.Lin.rzPlus _ _ _ q79 _ (@Tropic.Lin.rzNeg _ q57 _ (@Tropic.Lin.radd _ q57 q26 _ (@Tropic.spot_intro _ q57 20 q26 95 rfl rfl) q25 _ (@Tropic.spot_intro _ q57 21 q25 95 rfl rfl) q23 _
       (Tropic.spot_intro Mist.kit q57 19 q23 95 rfl rfl) (@Tropic.Op.subRow _ q23 q25)))
     have q81 := Tropic.spot_intro Mist.kit q57 23 (Real.log q27) 95 rfl rfl
     have q82 := Tropic.Lin.rscale _ _ _ _ q81 _ _ q66 _ _ (Mist.Rule.log_pow r 2)
     have q83 := Tropic.spot_intro Mist.kit q57 22 (Tropic.Op.sub Mist.kit q20 q25) 95 rfl rfl
     have q84 := Tropic.Lin.radd _ _ _ _ q83 _ _ (Tropic.spot_intro Mist.kit q57 21 q25 95 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q57 16 q20 95 rfl rfl) (Tropic.Op.subRow Mist.kit q20 q25)
     have q85 := Tropic.Lin.rzPlus _ _ _ q80 _ (Tropic.Lin.rzPlus _ _ _ q84 _ q82)
     have q86 := Tropic.Lin.rzPlus _ _ _ q74 _ (Tropic.Lin.rzPlus _ _ _ q77 _ q85)
     have q87 := Tropic.spot_intro Mist.kit q57 25 (Real.log q29) 95 rfl rfl
     have q88 := Tropic.spot_intro Mist.kit q57 24 (Real.log q28) 95 rfl rfl
     have q89 := Tropic.Lin.radd _ _ _ _ q87 _ _ q88 _ _ (Tropic.spot_intro Mist.kit q57 26 q30 95 rfl rfl) rfl
     have q90 := Tropic.Lin.rzPlus _ _ _ q89 _ (@Tropic.Lin.rzNeg _ q57 _ (@Tropic.Lin.radd _ q57 q33 _ (@Tropic.spot_intro _ q57 27 q33 95 rfl rfl) q32 _ (@Tropic.spot_intro _ q57 28 q32 95 rfl rfl) q30 _
       (Tropic.spot_intro Mist.kit q57 26 q30 95 rfl rfl) (@Tropic.Op.subRow _ q30 q32)))
     have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q57 _ (@Tropic.Lin.rscale _ q57 _ _ (@Tropic.spot_intro _ q57 24 _ 95 rfl rfl) _ _ q58 1 2 (@Mist.Rule.log_pow _ 2))) _ q90
     have q92 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log r)
     have q93 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q57 30 q34 95 rfl rfl) _ _ q66 _ _ q62 q92
     have q94 := Tropic.spot_intro Mist.kit q57 31 (Real.log q35) 95 rfl rfl
     have q95 := Tropic.spot_intro Mist.kit q57 18 (Tropic.Step.zero Mist.kit) 95 rfl rfl
     have q96 := Tropic.Lin.radd _ _ _ _ q94 _ _ q87 _ _ q95 (Mist.Rule.log_inv q29)
     have q97 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q93) _ (Tropic.Lin.rzNeg _ _ _ q96)
     have q98 := Tropic.spot_intro Mist.kit q57 29 (Tropic.Op.sub Mist.kit (Real.log q27) q32) 95 rfl rfl
     have q99 := Tropic.Lin.radd _ _ _ _ q98 _ _ (Tropic.spot_intro Mist.kit q57 28 q32 95 rfl rfl) _ _ q81 (Tropic.Op.subRow Mist.kit (Real.log q27) q32)
     have q100 := Tropic.Lin.rzPlus _ _ _ q91 _ (Tropic.Lin.rzPlus _ _ _ q99 _ q97)
     have q101 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q57 q5 _ (Tropic.spot_intro Mist.kit q57 1 q5 95 rfl rfl) _ _ (@Tropic.spot_intro _ q57 35 _ 95 rfl rfl) (@Mist.Rule.eq_log q3 q38 (@Mist.Abs.div K _ v q2 D)))
     have q102 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q57 _ (@Tropic.Lin.radd _ q57 _ _ (@Tropic.spot_intro _ q57 34 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q57 35 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q57 33 _ 95 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q101
     have q103 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q57 q37 _ (@Tropic.spot_intro _ q57 32 q37 95 rfl rfl) _ _ q94 _ _ (@Tropic.spot_intro _ q57 33 _ 95 rfl rfl) rfl) _ q102
     have q104 := Tropic.Lin.radd Mist.kit q57 q41 (Tropic.Pack.spot (Nat.pow 95 36)) (Tropic.spot_intro Mist.kit q57 36 q41 95 rfl rfl) q37 (Tropic.Pack.spot (Nat.pow 95 32)) (Tropic.spot_intro Mist.kit q57 32 q37 95 rfl rfl) q40
       (Tropic.Pack.spot (Nat.pow 95 37)) (Tropic.spot_intro Mist.kit q57 37 q40 95 rfl rfl) (Tropic.Op.subRow Mist.kit q40 q37)
     have q105 := Tropic.Lin.rzNeg Mist.kit q57 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 36)) (Tropic.Pack.spot (Nat.pow 95 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 37)))) q104
     have q106 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q57 3 q7 95 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q57 13 q17 95 rfl rfl) _ _ (@Tropic.spot_intro _ q57 38 _ 95 rfl rfl) rfl
     have q107 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q57 q40 _ (Tropic.spot_intro Mist.kit q57 37 q40 95 rfl rfl) _ _ (@Tropic.spot_intro _ q57 40 _ 95 rfl rfl) (@Mist.Rule.eq_log q39 q42 (@Mist.Abs.mul K _ v _ _)))
     have q108 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q57 _ (@Tropic.Lin.radd _ q57 q43 _ (@Tropic.spot_intro _ q57 39 q43 95 rfl rfl) _ _ (@Tropic.spot_intro _ q57 40 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q57 38 _ 95 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q107
     have q109 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q105 _ q106) _ q108
     have q110 := Tropic.Lin.rzPlus _ _ _ q100 _ (Tropic.Lin.rzPlus _ _ _ q103 _ q109)
     have q111 := Tropic.Lin.ofZero _ _ true q34 _ (Tropic.Lin.rzPlus _ _ _ q86 _ q110)
     have q112 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q113 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 18))) (Tropic.Lin.ofGood _ _ _ q34 _ _ _ q95 q112) 2
     have q114 := Tropic.Step.of_zero Mist.kit (Real.log q4) true Real.log_one
     have q115 := Tropic.Lin.plus _ _ _ _ _ q113 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 2))) (Tropic.Lin.ofGood _ _ _ q34 _ _ _ q62 q114)
     have q122 := fun (q120 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 r)) => @Iff.mp (r < 1) _ (Tropic.Op.ltNot Mist.kit r q4) hs (@Iff.mpr _ _ (@Tropic.Op.leSub _ q4 r) q120)
     have q123 := Tropic.Step.inv_good Mist.kit r q22 rfl true false
     have q125 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) r
     have q126 := Tropic.Step.inv_good Mist.kit r q22 rfl true true
     have q128 := fun (q124 : ¬Tropic.Good Mist.kit true false q22) => @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q125 hr (Iff.mp q126 (Tropic.Step.sign_cover _ _ q124))
     have q129 := Mist.Rule.bridge_pn q4 r false q122 (Iff.mp q123 (Classical.byContradiction q128))
     have q132 := Tropic.Lin.rzPlus _ _ _ q64 _ (@Tropic.Lin.rzNeg _ q57 _ (@Tropic.Lin.radd _ q57 _ _ (@Tropic.spot_intro _ q57 41 _ 95 rfl rfl) _ _ q58 q44 _ (@Tropic.spot_intro _ q57 42 q44 95 rfl rfl) rfl))
     have q133 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q57 43 q46 95 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q57 44 q45 95 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q57 42 q44 95 rfl rfl) (Tropic.Op.subRow Mist.kit q44 q45)
     have q134 := Tropic.Lin.radd Mist.kit q57 q47 (Tropic.Pack.spot (Nat.pow 95 45)) (Tropic.spot_intro Mist.kit q57 45 q47 95 rfl rfl) q45 (Tropic.Pack.spot (Nat.pow 95 44)) (Tropic.spot_intro Mist.kit q57 44 q45 95 rfl rfl) q14
       (Tropic.Pack.spot (Nat.pow 95 9)) (Tropic.spot_intro Mist.kit q57 9 q14 95 rfl rfl) (Tropic.Op.subRow Mist.kit q14 q45)
     have q135 := Tropic.Lin.rzNeg Mist.kit q57 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 45)) (Tropic.Pack.spot (Nat.pow 95 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 9)))) q134
     have q136 := Tropic.Lin.rzPlus _ _ _ q135 _ (Tropic.Lin.rzNeg _ _ _ q67)
     have q137 := Tropic.Lin.rzPlus _ _ _ q132 _ (Tropic.Lin.rzPlus _ _ _ q133 _ q136)
     have q138 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q57 48 q52 95 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q57 49 q51 95 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q57 47 q49 95 rfl rfl) (Tropic.Op.subRow Mist.kit q49 q51)
     have q139 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q57 _ (@Tropic.Lin.radd _ q57 _ _ (@Tropic.spot_intro _ q57 46 _ 95 rfl rfl) _ _ q58 q49 _ (@Tropic.spot_intro _ q57 47 q49 95 rfl rfl) rfl)) _ q138
     have q140 := Tropic.Lin.rzPlus _ _ _ q82 _ (@Tropic.Lin.rzNeg _ q57 _ (@Tropic.Lin.rscale _ q57 _ _ q88 _ _ q58 1 2 (@Mist.Rule.log_pow _ 2)))
     have q141 := Tropic.spot_intro Mist.kit q57 50 (Tropic.Op.sub Mist.kit q51 (Real.log q4)) 95 rfl rfl
     have q142 := Tropic.Lin.radd _ _ _ _ q141 _ _ q62 _ _ (Tropic.spot_intro Mist.kit q57 49 q51 95 rfl rfl) (Tropic.Op.subRow Mist.kit q51 (Real.log q4))
     have q143 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q69 _ q139) _ (Tropic.Lin.rzPlus _ _ _ q142 _ q140)
     have q144 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q57 _ (@Tropic.Lin.radd _ q57 q33 _ (@Tropic.spot_intro _ q57 27 q33 95 rfl rfl) q32 _ (Tropic.spot_intro Mist.kit q57 28 q32 95 rfl rfl) q30 _
       (Tropic.spot_intro Mist.kit q57 26 q30 95 rfl rfl) (@Tropic.Op.subRow _ q30 q32))) _ q99
     have q145 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q57 _ (Tropic.Lin.rzNeg _ _ _ q93) 2) _ (@Tropic.Lin.rzPlus _ q57 _ (Tropic.Lin.rzNeg _ _ _ q96) _ (@Tropic.Lin.radd _ q57 q37 _
       (Tropic.spot_intro Mist.kit q57 32 q37 95 rfl rfl) _ _ q94 _ _ (@Tropic.spot_intro _ q57 33 _ 95 rfl rfl) rfl))
     have q146 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q89 _ q144) _ q145
     have q147 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q57 _ _ (@Tropic.spot_intro _ q57 34 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q57 35 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q57 33 _ 95 rfl rfl) (@Tropic.Op.subRow _ _ _))
     have q148 := Tropic.spot_intro Mist.kit q57 51 (Tropic.Op.sub Mist.kit q37 q54) 95 rfl rfl
     have q149 := Tropic.Lin.radd _ _ _ _ q148 _ _ (Tropic.spot_intro Mist.kit q57 52 q54 95 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q57 32 q37 95 rfl rfl) (Tropic.Op.subRow Mist.kit q37 q54)
     have q150 := Tropic.Lin.rzPlus _ _ _ q147 _ (Tropic.Lin.rzPlus _ _ _ q101 _ q149)
     have q151 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q57 q54 _ (Tropic.spot_intro Mist.kit q57 52 q54 95 rfl rfl) _ _ (@Tropic.spot_intro _ q57 55 _ 95 rfl rfl) (@Mist.Rule.eq_log q53 q55 (@Mist.Abs.mul K _ v _ _)))
     have q152 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q57 _ (@Tropic.Lin.radd _ q57 q56 _ (@Tropic.spot_intro _ q57 54 q56 95 rfl rfl) _ _ (@Tropic.spot_intro _ q57 55 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q57 53 _ 95 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q151
     have q153 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q57 _ _ (@Tropic.spot_intro _ q57 46 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q57 41 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ q57 53 _ 95 rfl rfl) rfl) _ q152
     have q154 := Tropic.Lin.rzPlus _ _ _ q146 _ (Tropic.Lin.rzPlus _ _ _ q150 _ q153)
     have q155 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q137 _ q143) _ q154
     have q156 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 2))) (Tropic.Lin.ofGood _ _ _ q34 _ _ _ q62 q114) 2
     have q157 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 18))) (Tropic.Lin.ofGood _ _ _ q34 _ _ _ q95 q112) _ q156
     have q158 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q34 _ q155) _ q157
     have q162 := Mist.Rule.eq_sign _ _ true (@Mist.Abs.div K qi1 v q2 D)
     let q164 := Tropic.Op.sub Mist.kit q39 q36
     have q167 := Tropic.Step.inv_good Mist.kit q29 q35 rfl true false
     have q168 := Iff.mpr q167 (@And.left _ _ (@Mist.Abs.basic K _ v _))
     have q173 := @Mist.Abs.mul K qi1 v (h j x) (DFunLike.coe L (g u))
     have q176 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (W x)
     have q178 := fun (q175 : Tropic.Good Mist.kit false false (W x)) => @Iff.mp (0 < W x) (¬Tropic.Good Mist.kit true true (W x)) q176 wx (Tropic.Step.of_zero Mist.kit (W x) true q175)
     have q181 := fun (q179 : ¬Tropic.Good Mist.kit true false (W x)) => @Iff.mp (0 < W x) (¬Tropic.Good Mist.kit true true (W x)) q176 wx (Tropic.Step.sign_cover _ _ q179)
     have q182 := Tropic.Step.prod_sign _ q6 _ q9 rfl false _ (@And.left _ _ (@Mist.Abs.basic K _ v _)) (Classical.byContradiction q181)
     let q185 := Tropic.Op.sub Mist.kit q13 q9
     let q203 := Tropic.Op.sub Mist.kit q36 q53
     have q205 := @Mist.Abs.mul K qi1 v (g u x) (DFunLike.coe L (h j))
     have q212 := Tropic.Step.prod_sign _ q11 _ q12 rfl false _ (@And.left _ _ (@Mist.Abs.basic K _ v _)) (Classical.byContradiction q181)
     have q245 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 q15)) (Tropic.Op.leSub Mist.kit q13 q15) (he j)
     have q297 := Tropic.Step.prod_sign _ q48 _ q50 rfl false _ (@And.left _ _ (@Mist.Abs.basic K _ v _)) (Classical.byContradiction q181)
     have q303 := Tropic.Step.inv_good Mist.kit r q22 rfl false false
     have q304 := Tropic.Step.inv_good Mist.kit q29 q35 rfl true true
     have q305 := Tropic.Step.inv_good Mist.kit q29 q35 rfl false false
     have q313 := fun (q302 : Tropic.Good Mist.kit false false q29) => have q306 := (Iff.mp q304 (Tropic.Step.of_zero _ _ true (Iff.mpr q305 q302)) :); have q307 := (Tropic.Step.prod_sign _ _ q28 q31 rfl _ false q306
       (Tropic.Step.pow_even Mist.kit (W x) q28 1 rfl) :); have q308 := (Mist.Rule.bridge_nn q27 q31 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q27 q31) hminor) q307 :); have q309 := (Tropic.Step.sign_zero _ _
       (Tropic.Step.pow_even Mist.kit r q27 1 rfl) q308 :); have q310 := (@Iff.mp (Tropic.Good Mist.kit false false q27) (Tropic.Good Mist.kit false false r) (Tropic.Step.pow_zero_link Mist.kit r q27 1 rfl) q309 :);
       have q311 := (Iff.mp q126 (Tropic.Step.of_zero _ _ true (Iff.mpr q303 q310)) :); (@Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q125 hr q311 :)
     have q317 := fun (q314 : Tropic.Good Mist.kit false false q28) => have q315 := (Tropic.Step.of_zero Mist.kit (W x) true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link _ _ q28 1 rfl) q314) :);
       (@Iff.mp (0 < W x) (¬Tropic.Good Mist.kit true true (W x)) q176 wx q315 :)
     have q318 := Tropic.Step.prod_nz Mist.kit q29 q28 q31 (@Eq.refl ℝ q31) q313 q317
     have q319 := Tropic.Step.of_zero Mist.kit q33 false (Mist.Rule.log_mul _ _ _ rfl q318)
     have q320 := Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro Mist.kit q57 27 q33 95 rfl rfl) q319
     have q326 := fun (q323 : Tropic.Good Mist.kit true true q27) => have q324 := (Tropic.Step.of_zero _ _ true (@Iff.mpr _ _ q303 (@Iff.mp _ _ (Tropic.Step.pow_zero_link Mist.kit r q27 1 rfl) (@Tropic.Step.sign_zero _ q27
       (Tropic.Step.pow_even Mist.kit r q27 1 rfl) q323))) :); (@Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q125 hr (Iff.mp q126 q324) :)
     have q327 := Mist.Rule.bridge_lr q27 q31 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q27 q31) hminor) q326
     have q340 := fun (q333 : Tropic.Good Mist.kit false false q35) => have q334 := (Tropic.Step.prod_sign _ _ q28 q31 rfl _ false (@Iff.mp _ _ q304 (@Tropic.Step.of_zero _ q35 _ q333)) (Tropic.Step.pow_even Mist.kit (W x) q28 1 rfl) :);
       have q335 := (Mist.Rule.bridge_nn q27 q31 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q27 q31) hminor) q334 :); have q336 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit r q27 1 rfl) q335 :); have q337 := (@Iff.mp
       (Tropic.Good Mist.kit false false q27) (Tropic.Good Mist.kit false false r) (Tropic.Step.pow_zero_link Mist.kit r q27 1 rfl) q336 :); have q338 := (Iff.mp q126 (Tropic.Step.of_zero _ _ true (Iff.mpr q303 q337)) :);
       (@Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q125 hr q338 :)
     have q352 := @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q125 hr
     have q525 := fun (q523 : Tropic.Good Mist.kit false false q4) => Mist.Rule.bridge_pn q4 r false q122 (Iff.mp q123 (Classical.byContradiction q128)) (Tropic.Step.of_zero _ _ true q523)
     have q528 := fun (q526 : Tropic.Good Mist.kit false false q22) => @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q125 hr (Iff.mp q126 (Tropic.Step.of_zero _ _ true q526))
     have q529 := Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.divRow Mist.kit q4 r) q525 q528
     have q530 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q4 r) q529
     have q531 := Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro Mist.kit q57 20 q26 95 rfl rfl) (Tropic.Step.of_zero Mist.kit q26 false q530)
     have q533 := @FloorSemiring.instCharZero ℝ Real.instRing.toSemiring Real.partialOrder FloorRing.toFloorSemiring
     have q534 := @one_pos _ _ _ _ Real.instZeroLEOneClass (@NeZero.charZero_one _ _ q533)
     have q535 := first cov _ _ hL _ (Wide.mem wide u) _ q534 (Wide.bound wide u)
     have q536 := @Iff.mp (q16 * W x ≤ 1 / r) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q19 q24)) (Tropic.Op.leSub Mist.kit q19 q24) q535
     have q538 := Tropic.Step.prod_sign _ q16 _ q19 rfl false _ (@And.left _ _ (@Mist.Abs.basic K _ v _)) (Classical.byContradiction q181)
     have q551 := fun (q1 : ¬q3 < 1) => have q118 := (fun (q116 : ¬Tropic.Op.le Mist.kit q4 q3) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot _ q3 q4) q116) :); have q119 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q3))
       (Tropic.Op.leSub Mist.kit q4 q3) (Classical.byContradiction q118) :); have q130 := (Tropic.Lin.ofGood _ _ true q34 true _ _ q63 (Mist.Rule.bridge_lr q4 q3 false q119 q129) :); have q172 := (fun
       (q166 : Tropic.Good Mist.kit true true q36) => have q169 := (Tropic.Step.prod_sign _ _ _ q38 (Tropic.Op.divRow Mist.kit q36 q29) _ _ q166 q168 :); have q170 := (@Iff.mpr (Tropic.Good Mist.kit true true q3)
       (Tropic.Good Mist.kit true true q38) q162 q169 :); (Mist.Rule.bridge_pn q4 r false q122 (Iff.mp q123 (Classical.byContradiction q128)) (Mist.Rule.bridge_nn q4 q3 true q119 q170) :) :); have q272 := (fun
       (q246 : Tropic.Good Mist.kit true true q13) => have q254 := (fun (q252 : ¬Tropic.Good Mist.kit true true q9) => Mist.Rule.bridge_np q13 q9 false (Tropic.Op.maxX Mist.kit q9 q12) q252 q246 :);
       have q255 := (Tropic.Step.sign_zero _ _ q182 (Classical.byContradiction q254) :); have q257 := (fun (q251 : ¬Tropic.Good Mist.kit false false q6) => Tropic.Step.prod_nz Mist.kit q6 (W x) q9 (@Eq.refl ℝ q9) q251 q178 q255 :);
       have q258 := (Tropic.Step.prod_left Mist.kit q6 q16 q42 rfl (Classical.byContradiction q257) :); have q259 := (@Iff.mpr (Tropic.Good Mist.kit true true q39) (Tropic.Good Mist.kit true true q42) (Mist.Rule.eq_sign _ _ true q173)
       (Tropic.Step.of_zero _ _ true q258) :); have q261 := (fun (q249 : ¬q36 ≤ q53) => have q250 := (@Iff.mp _ (Tropic.Good Mist.kit false false q164) (Tropic.Op.eqSub Mist.kit q39 q36) (@Tropic.Op.orElim _ _ (@And.left _ _
       (@Mist.Ultra.sub K _ v _ _ qi2)) q249) :); (Mist.Rule.bridge_np q39 q36 false (Tropic.Step.of_zero _ _ false q250) q172 q259 :) :); have q262 := (@Iff.mp _ (Tropic.Good Mist.kit true true q203) (Tropic.Op.leSub Mist.kit q36 q53)
       (Classical.byContradiction q261) :); have q268 := (fun (q248 : Tropic.Good Mist.kit false false q11) => have q263 := (Tropic.Step.prod_sign _ q48 _ q55 rfl false _ (@And.left _ _ (@Mist.Abs.basic K _ v _))
       (Tropic.Step.of_zero Mist.kit q11 true q248) :); have q264 := (@Iff.mpr (Tropic.Good Mist.kit true true q53) (Tropic.Good Mist.kit true true q55) (Mist.Rule.eq_sign _ _ true q205) q263 :);
       have q265 := (Tropic.Step.prod_sign Mist.kit q36 q35 q38 (Tropic.Op.divRow Mist.kit q36 q29) true false (Mist.Rule.bridge_nn q36 q53 true q262 q264) q168 :); have q266 := (@Iff.mpr (Tropic.Good Mist.kit true true q3)
       (Tropic.Good Mist.kit true true q38) q162 q265 :); (Mist.Rule.bridge_pn q4 r false q122 (Iff.mp q123 (Classical.byContradiction q128)) (Mist.Rule.bridge_nn q4 q3 true q119 q266) :) :); have q270 := (fun
       (q247 : Tropic.Good Mist.kit true true q12) => Tropic.Step.prod_nz Mist.kit q11 (W x) q12 (@Eq.refl ℝ q12) q268 q178 (Tropic.Step.sign_zero _ _ q212 q247) :); (Mist.Rule.bridge_np q13 q12 false
       (Tropic.Op.maxY Mist.kit q9 q12) q270 q246 :) :); have q273 := (Tropic.Lin.ofGood _ _ true q34 true _ _ q68 (Mist.Rule.bridge_lr q13 q15 false q245 q272) :); have q332 := (fun (q328 : Tropic.Good Mist.kit false false q36) =>
       have q329 := (Tropic.Step.prod_sign _ _ _ q38 (Tropic.Op.divRow Mist.kit q36 q29) _ _ (Tropic.Step.of_zero Mist.kit q36 true q328) q168 :); have q330 := (@Iff.mpr (Tropic.Good Mist.kit true true q3)
       (Tropic.Good Mist.kit true true q38) q162 q329 :); (Mist.Rule.bridge_pn q4 r false q122 (Iff.mp q123 (Classical.byContradiction q128)) (Mist.Rule.bridge_nn q4 q3 true q119 q330) :) :);
       have q341 := (Tropic.Step.prod_nz Mist.kit q36 q35 q38 (Tropic.Op.divRow Mist.kit q36 q29) q332 q340 :); have q342 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q36 q29) q341 :); have q343 := (Tropic.Step.of_zero Mist.kit
       (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q37 (Real.log q35)) (Real.log q38)) false q342 :); have q344 := (Tropic.Lin.ofGood _ _ _ q34 _ _ _ (@Tropic.spot_intro _ q57 34 _ 95 rfl rfl) q343 :);
       have q345 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 29))) (Tropic.Lin.ofGood _ _ true q34 true _ _ q98 q327) (Tropic.Pack.spot (Nat.pow 95 34)) q344 :); have q354 := (fun
       (q131 : Tropic.Good Mist.kit false false q6) => have q192 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ _ (Tropic.Step.of_zero Mist.kit q6 true q131) (Classical.byContradiction q181) :); have q216 := (fun
       (q184 : Tropic.Good Mist.kit false false q185) => have q193 := (Mist.Rule.bridge_nn q13 q9 true (Tropic.Step.of_zero _ _ true q184) q192 :); have q195 := (fun (q191 : ¬Tropic.Good Mist.kit true true q9) =>
       Mist.Rule.bridge_np q13 q9 false (Tropic.Op.maxX Mist.kit q9 q12) q191 q193 :); have q196 := (Tropic.Step.sign_zero _ _ q182 (Classical.byContradiction q195) :); have q198 := (fun (q190 : ¬Tropic.Good Mist.kit false false q6) =>
       Tropic.Step.prod_nz Mist.kit q6 (W x) q9 (@Eq.refl ℝ q9) q190 q178 q196 :); have q199 := (Tropic.Step.prod_left Mist.kit q6 q16 q42 rfl (Classical.byContradiction q198) :); have q200 := (@Iff.mpr (Tropic.Good Mist.kit true true q39)
       (Tropic.Good Mist.kit true true q42) (Mist.Rule.eq_sign _ _ true q173) (Tropic.Step.of_zero _ _ true q199) :); have q202 := (fun (q188 : ¬q36 ≤ q53) => have q189 := (@Iff.mp _ (Tropic.Good Mist.kit false false q164)
       (Tropic.Op.eqSub Mist.kit q39 q36) (@Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.sub K _ v _ _ qi2)) q188) :); (Mist.Rule.bridge_np q39 q36 false (Tropic.Step.of_zero _ _ false q189) q172 q200 :) :); have q204 := (@Iff.mp _
       (Tropic.Good Mist.kit true true q203) (Tropic.Op.leSub Mist.kit q36 q53) (Classical.byContradiction q202) :); have q211 := (fun (q187 : Tropic.Good Mist.kit false false q11) =>
       have q206 := (Tropic.Step.prod_sign _ q48 _ q55 rfl false _ (@And.left _ _ (@Mist.Abs.basic K _ v _)) (Tropic.Step.of_zero Mist.kit q11 true q187) :); have q207 := (@Iff.mpr (Tropic.Good Mist.kit true true q53)
       (Tropic.Good Mist.kit true true q55) (Mist.Rule.eq_sign _ _ true q205) q206 :); have q208 := (Tropic.Step.prod_sign Mist.kit q36 q35 q38 (Tropic.Op.divRow Mist.kit q36 q29) true false
       (Mist.Rule.bridge_nn q36 q53 true q204 q207) q168 :); have q209 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q38) q162 q208 :); (Mist.Rule.bridge_pn q4 r false q122 (Iff.mp q123
       (Classical.byContradiction q128)) (Mist.Rule.bridge_nn q4 q3 true q119 q209) :) :); have q214 := (fun (q186 : Tropic.Good Mist.kit true true q12) => Tropic.Step.prod_nz Mist.kit q11 (W x) q12 (@Eq.refl ℝ q12) q211 q178
       (Tropic.Step.sign_zero _ _ q212 q186) :); (Mist.Rule.bridge_np q13 q12 false (Tropic.Op.maxY Mist.kit q9 q12) q214 q193 :) :); have q217 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp _ _ _ q216) :); have q238 := (fun
       (q159 : Tropic.Good Mist.kit false false q11) => have q218 := (Tropic.Step.prod_sign _ _ _ q12 rfl _ _ (Tropic.Step.of_zero Mist.kit q11 true q159) (Classical.byContradiction q181) :); have q220 := (fun
       (q183 : ¬Tropic.Good Mist.kit true true q9) => Mist.Rule.bridge_np q13 q9 false (Tropic.Op.maxX Mist.kit q9 q12) q183 (Mist.Rule.bridge_nn q13 q12 true q217 q218) :); have q221 := (Tropic.Step.sign_zero _ _ q182
       (Classical.byContradiction q220) :); have q223 := (fun (q174 : ¬Tropic.Good Mist.kit false false q6) => Tropic.Step.prod_nz Mist.kit q6 (W x) q9 (@Eq.refl ℝ q9) q174 q178 q221 :);
       have q224 := (Tropic.Step.prod_left Mist.kit q6 q16 q42 rfl (Classical.byContradiction q223) :); have q225 := (@Iff.mpr (Tropic.Good Mist.kit true true q39) (Tropic.Good Mist.kit true true q42) (Mist.Rule.eq_sign _ _ true q173)
       (Tropic.Step.of_zero _ _ true q224) :); have q227 := (fun (q163 : ¬q36 ≤ q53) => have q165 := (@Iff.mp _ (Tropic.Good Mist.kit false false q164) (Tropic.Op.eqSub Mist.kit q39 q36) (@Tropic.Op.orElim _ _ (@And.left _ _
       (@Mist.Ultra.sub K _ v _ _ qi2)) q163) :); (Mist.Rule.bridge_np q39 q36 false (Tropic.Step.of_zero _ _ false q165) q172 q225 :) :); have q228 := (@Iff.mp _ (Tropic.Good Mist.kit true true q203) (Tropic.Op.leSub Mist.kit q36 q53)
       (Classical.byContradiction q227) :); have q234 := (fun (q161 : Tropic.Good Mist.kit false false q11) => have q229 := (Tropic.Step.prod_sign _ q48 _ q55 rfl false _ (@And.left _ _ (@Mist.Abs.basic K _ v _))
       (Tropic.Step.of_zero Mist.kit q11 true q161) :); have q230 := (@Iff.mpr (Tropic.Good Mist.kit true true q53) (Tropic.Good Mist.kit true true q55) (Mist.Rule.eq_sign _ _ true q205) q229 :);
       have q231 := (Tropic.Step.prod_sign Mist.kit q36 q35 q38 (Tropic.Op.divRow Mist.kit q36 q29) true false (Mist.Rule.bridge_nn q36 q53 true q228 q230) q168 :); have q232 := (@Iff.mpr (Tropic.Good Mist.kit true true q3)
       (Tropic.Good Mist.kit true true q38) q162 q231 :); (Mist.Rule.bridge_pn q4 r false q122 (Iff.mp q123 (Classical.byContradiction q128)) (Mist.Rule.bridge_nn q4 q3 true q119 q232) :) :); have q236 := (fun
       (q160 : Tropic.Good Mist.kit true true q12) => Tropic.Step.prod_nz Mist.kit q11 (W x) q12 (@Eq.refl ℝ q12) q234 q178 (Tropic.Step.sign_zero _ _ q212 q160) :); (Mist.Rule.bridge_np q13 q12 false (Tropic.Op.maxY Mist.kit q9 q12) q236
       (Mist.Rule.bridge_nn q13 q12 true q217 q218) :) :); have q239 := (Tropic.Step.prod_nz Mist.kit q11 (W x) q12 rfl q238 q178 :); have q240 := (Tropic.Step.of_zero Mist.kit q46 true (Mist.Rule.log_mul _ _ _ rfl q239) :);
       have q241 := (Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro Mist.kit q57 43 q46 95 rfl rfl) q240 :); have q242 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 0))) q130 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 95 43))) q241 :); have q243 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp _ _ _ q216) :); have q244 := (Tropic.Lin.ofGood Mist.kit q57 true q34 false q47 (Tropic.Pack.spot (Nat.pow 95 45))
       (Tropic.spot_intro Mist.kit q57 45 q47 95 rfl rfl) (Tropic.Step.of_zero Mist.kit q47 false q243) :); have q274 := (Tropic.Lin.plus Mist.kit q57 true q34 (Tropic.Pack.spot (Nat.pow 95 45)) q244 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 95 12))) q273 :); have q275 := (Tropic.Lin.plus _ _ _ _ _ q158 _ (Tropic.Lin.plus _ _ _ _ _ q242 _ q274) :); have q281 := (fun (q279 : ¬Tropic.Good Mist.kit false false q6) => Tropic.Step.prod_nz Mist.kit q6 (W x) q9
       (@Eq.refl ℝ q9) q279 q178 (Tropic.Step.sign_zero _ _ q182 q192) :); have q282 := (Tropic.Step.prod_left Mist.kit q6 q16 q42 rfl (Classical.byContradiction q281) :); have q283 := (@Iff.mpr (Tropic.Good Mist.kit true true q39)
       (Tropic.Good Mist.kit true true q42) (Mist.Rule.eq_sign _ _ true q173) (Tropic.Step.of_zero _ _ true q282) :); have q285 := (fun (q277 : ¬q36 ≤ q53) => have q278 := (@Iff.mp _ (Tropic.Good Mist.kit false false q164)
       (Tropic.Op.eqSub Mist.kit q39 q36) (@Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.sub K _ v _ _ qi2)) q277) :); (Mist.Rule.bridge_np q39 q36 false (Tropic.Step.of_zero _ _ false q278) q172 q283 :) :); have q286 := (@Iff.mp _
       (Tropic.Good Mist.kit true true q203) (Tropic.Op.leSub Mist.kit q36 q53) (Classical.byContradiction q285) :); have q292 := (fun (q276 : Tropic.Good Mist.kit false false q48) =>
       have q287 := (Tropic.Step.prod_sign _ _ q11 q55 rfl _ false (Tropic.Step.of_zero Mist.kit q48 true q276) (@And.left _ _ (@Mist.Abs.basic K _ v _)) :); have q288 := (@Iff.mpr (Tropic.Good Mist.kit true true q53)
       (Tropic.Good Mist.kit true true q55) (Mist.Rule.eq_sign _ _ true q205) q287 :); have q289 := (Tropic.Step.prod_sign Mist.kit q36 q35 q38 (Tropic.Op.divRow Mist.kit q36 q29) true false
       (Mist.Rule.bridge_nn q36 q53 true q286 q288) q168 :); have q290 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q38) q162 q289 :); (Mist.Rule.bridge_pn q4 r false q122 (Iff.mp q123
       (Classical.byContradiction q128)) (Mist.Rule.bridge_nn q4 q3 true q119 q290) :) :); have q293 := (Tropic.Step.prod_nz Mist.kit q48 (W x) q50 rfl q292 q178 :); have q294 := (Tropic.Step.of_zero Mist.kit q52 true
       (Mist.Rule.log_mul _ _ _ rfl q293) :); have q295 := (Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro Mist.kit q57 48 q52 95 rfl rfl) q294 :); have q299 := (fun (q296 : Tropic.Good Mist.kit true true q50) =>
       Tropic.Step.prod_nz Mist.kit q48 (W x) q50 (@Eq.refl ℝ q50) q292 q178 (Tropic.Step.sign_zero _ _ q297 q296) :); have q300 := (Mist.Rule.bridge_lr q50 q4 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q50 q4)
       (@Wide.bound X K I _ v W S d r g wide u x)) q299 :); have q301 := (Tropic.Lin.ofGood _ _ true q34 true _ _ q141 q300 :); have q321 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 50))) q301
       (Tropic.Pack.spot (Nat.pow 95 27)) q320 :); have q322 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 48))) q295 _ q321 :); have q346 := (Tropic.Step.prod_nz Mist.kit q48 q11 q55 rfl q292 q238 :);
       have q347 := (Tropic.Step.of_zero Mist.kit q56 false (Mist.Rule.log_mul _ _ _ rfl q346) :); have q348 := (Tropic.Lin.ofGood Mist.kit q57 true q34 false q56 (Tropic.Pack.spot (Nat.pow 95 54))
       (Tropic.spot_intro Mist.kit q57 54 q56 95 rfl rfl) q347 :); have q349 := (Tropic.Lin.ofGood _ _ true q34 true _ _ q148 (Mist.Rule.bridge_lr q36 q53 false q286 q172) :); have q350 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 95 51))) q349 (Tropic.Pack.spot (Nat.pow 95 54)) q348 :); have q351 := (Tropic.Lin.plus _ _ _ _ _ q322 _ (Tropic.Lin.plus _ _ _ _ _ q345 _ q350) :); (Tropic.Lin.finish Mist.kit q57 true q34 true
       (Tropic.Pack.spot (Nat.pow 95 30)) (Tropic.spot_intro Mist.kit q57 30 q34 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 0)) (Tropic.Pack.spot (Nat.pow 95 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 41))
       (Tropic.Pack.spot (Nat.pow 95 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 42)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 43)) (Tropic.Pack.spot (Nat.pow 95 44)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 42)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 45)) (Tropic.Pack.spot (Nat.pow 95 44))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 95 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 11)) 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 12)) (Tropic.Pack.spot (Nat.pow 95 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 95 46)) (Tropic.Pack.spot (Nat.pow 95 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 47))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 48)) (Tropic.Pack.spot (Nat.pow 95 49)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 47)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 50)) (Tropic.Pack.spot (Nat.pow 95 2))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 95 49)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 11)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 4)) 2)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 95 25)) (Tropic.Pack.spot (Nat.pow 95 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 26)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 27))
       (Tropic.Pack.spot (Nat.pow 95 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 29)) (Tropic.Pack.spot (Nat.pow 95 28))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 95 23)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 30)) (Tropic.Pack.spot (Nat.pow 95 11))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 95 2))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 31)) (Tropic.Pack.spot (Nat.pow 95 25))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 95 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 32)) (Tropic.Pack.spot (Nat.pow 95 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 33))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 34)) (Tropic.Pack.spot (Nat.pow 95 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 33))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 35))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 51)) (Tropic.Pack.spot (Nat.pow 95 52))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 95 32)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 46)) (Tropic.Pack.spot (Nat.pow 95 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 53))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 54)) (Tropic.Pack.spot (Nat.pow 95 55))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 53))))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 52)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 55)))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 18))) (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 95 2))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 43)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 95 45)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 48))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 95 50))) (Tropic.Pack.spot (Nat.pow 95 27)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 29))) (Tropic.Pack.spot (Nat.pow 95 34))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 95 51))) (Tropic.Pack.spot (Nat.pow 95 54)))))) (Tropic.Lin.plus _ _ _ _ _ q275 _ q351) 1 (@Tropic.checked _ q57 _ 95 rfl rfl) (Mist.Rule.bridge_s q4 r false q122 q352) :) :);
       have q355 := (Tropic.Step.prod_nz Mist.kit q6 (W x) q9 rfl q354 q178 :); have q356 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q8 q10) true (Mist.Rule.log_mul _ _ _ rfl q355) :);
       have q357 := (Tropic.Lin.ofGood _ _ _ q34 _ _ _ (@Tropic.spot_intro _ q57 6 _ 95 rfl rfl) q356 :); have q358 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 0))) q130 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 95 6))) q357 :); have q459 := (fun (q359 : Tropic.Good Mist.kit true true q9) => have q394 := (fun (q367 : Tropic.Good Mist.kit false false q185) => have q374 := (Mist.Rule.bridge_nn q13 q9 true
       (Tropic.Step.of_zero _ _ true q367) q359 :); have q376 := (fun (q373 : ¬Tropic.Good Mist.kit true true q9) => Mist.Rule.bridge_np q13 q9 false (Tropic.Op.maxX Mist.kit q9 q12) q373 q374 :);
       have q377 := (Tropic.Step.sign_zero _ _ q182 (Classical.byContradiction q376) :); have q379 := (fun (q372 : ¬Tropic.Good Mist.kit false false q6) => Tropic.Step.prod_nz Mist.kit q6 (W x) q9 (@Eq.refl ℝ q9) q372 q178 q377 :);
       have q380 := (Tropic.Step.prod_left Mist.kit q6 q16 q42 rfl (Classical.byContradiction q379) :); have q381 := (@Iff.mpr (Tropic.Good Mist.kit true true q39) (Tropic.Good Mist.kit true true q42) (Mist.Rule.eq_sign _ _ true q173)
       (Tropic.Step.of_zero _ _ true q380) :); have q383 := (fun (q370 : ¬q36 ≤ q53) => have q371 := (@Iff.mp _ (Tropic.Good Mist.kit false false q164) (Tropic.Op.eqSub Mist.kit q39 q36) (@Tropic.Op.orElim _ _ (@And.left _ _
       (@Mist.Ultra.sub K _ v _ _ qi2)) q370) :); (Mist.Rule.bridge_np q39 q36 false (Tropic.Step.of_zero _ _ false q371) q172 q381 :) :); have q384 := (@Iff.mp _ (Tropic.Good Mist.kit true true q203) (Tropic.Op.leSub Mist.kit q36 q53)
       (Classical.byContradiction q383) :); have q390 := (fun (q369 : Tropic.Good Mist.kit false false q11) => have q385 := (Tropic.Step.prod_sign _ q48 _ q55 rfl false _ (@And.left _ _ (@Mist.Abs.basic K _ v _))
       (Tropic.Step.of_zero Mist.kit q11 true q369) :); have q386 := (@Iff.mpr (Tropic.Good Mist.kit true true q53) (Tropic.Good Mist.kit true true q55) (Mist.Rule.eq_sign _ _ true q205) q385 :);
       have q387 := (Tropic.Step.prod_sign Mist.kit q36 q35 q38 (Tropic.Op.divRow Mist.kit q36 q29) true false (Mist.Rule.bridge_nn q36 q53 true q384 q386) q168 :); have q388 := (@Iff.mpr (Tropic.Good Mist.kit true true q3)
       (Tropic.Good Mist.kit true true q38) q162 q387 :); (Mist.Rule.bridge_pn q4 r false q122 (Iff.mp q123 (Classical.byContradiction q128)) (Mist.Rule.bridge_nn q4 q3 true q119 q388) :) :); have q392 := (fun
       (q368 : Tropic.Good Mist.kit true true q12) => Tropic.Step.prod_nz Mist.kit q11 (W x) q12 (@Eq.refl ℝ q12) q390 q178 (Tropic.Step.sign_zero _ _ q212 q368) :); (Mist.Rule.bridge_np q13 q12 false
       (Tropic.Op.maxY Mist.kit q9 q12) q392 q374 :) :); have q395 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp _ _ _ q394) :); have q416 := (fun (q360 : Tropic.Good Mist.kit false false q11) =>
       have q396 := (Tropic.Step.prod_sign _ _ _ q12 rfl _ _ (Tropic.Step.of_zero Mist.kit q11 true q360) (Classical.byContradiction q181) :); have q398 := (fun (q366 : ¬Tropic.Good Mist.kit true true q9) => Mist.Rule.bridge_np q13 q9 false
       (Tropic.Op.maxX Mist.kit q9 q12) q366 (Mist.Rule.bridge_nn q13 q12 true q395 q396) :); have q399 := (Tropic.Step.sign_zero _ _ q182 (Classical.byContradiction q398) :); have q401 := (fun
       (q365 : ¬Tropic.Good Mist.kit false false q6) => Tropic.Step.prod_nz Mist.kit q6 (W x) q9 (@Eq.refl ℝ q9) q365 q178 q399 :); have q402 := (Tropic.Step.prod_left Mist.kit q6 q16 q42 rfl (Classical.byContradiction q401) :);
       have q403 := (@Iff.mpr (Tropic.Good Mist.kit true true q39) (Tropic.Good Mist.kit true true q42) (Mist.Rule.eq_sign _ _ true q173) (Tropic.Step.of_zero _ _ true q402) :); have q405 := (fun (q363 : ¬q36 ≤ q53) =>
       have q364 := (@Iff.mp _ (Tropic.Good Mist.kit false false q164) (Tropic.Op.eqSub Mist.kit q39 q36) (@Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.sub K _ v _ _ qi2)) q363) :); (Mist.Rule.bridge_np q39 q36 false
       (Tropic.Step.of_zero _ _ false q364) q172 q403 :) :); have q406 := (@Iff.mp _ (Tropic.Good Mist.kit true true q203) (Tropic.Op.leSub Mist.kit q36 q53) (Classical.byContradiction q405) :); have q412 := (fun
       (q362 : Tropic.Good Mist.kit false false q11) => have q407 := (Tropic.Step.prod_sign _ q48 _ q55 rfl false _ (@And.left _ _ (@Mist.Abs.basic K _ v _)) (Tropic.Step.of_zero Mist.kit q11 true q362) :); have q408 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q53) (Tropic.Good Mist.kit true true q55) (Mist.Rule.eq_sign _ _ true q205) q407 :); have q409 := (Tropic.Step.prod_sign Mist.kit q36 q35 q38 (Tropic.Op.divRow Mist.kit q36 q29) true false
       (Mist.Rule.bridge_nn q36 q53 true q406 q408) q168 :); have q410 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q38) q162 q409 :); (Mist.Rule.bridge_pn q4 r false q122 (Iff.mp q123
       (Classical.byContradiction q128)) (Mist.Rule.bridge_nn q4 q3 true q119 q410) :) :); have q414 := (fun (q361 : Tropic.Good Mist.kit true true q12) => Tropic.Step.prod_nz Mist.kit q11 (W x) q12 (@Eq.refl ℝ q12) q412 q178
       (Tropic.Step.sign_zero _ _ q212 q361) :); (Mist.Rule.bridge_np q13 q12 false (Tropic.Op.maxY Mist.kit q9 q12) q414 (Mist.Rule.bridge_nn q13 q12 true q395 q396) :) :); have q417 := (Tropic.Step.prod_nz Mist.kit q11
       (W x) q12 rfl q416 q178 :); have q418 := (Tropic.Step.of_zero Mist.kit q46 true (Mist.Rule.log_mul _ _ _ rfl q417) :); have q419 := (Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro Mist.kit q57 43 q46 95 rfl rfl) q418 :);
       have q420 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 0))) q130 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 43))) q419 :); have q421 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp _ _ _ q394) :);
       have q422 := (Tropic.Lin.ofGood Mist.kit q57 true q34 false q47 (Tropic.Pack.spot (Nat.pow 95 45)) (Tropic.spot_intro Mist.kit q57 45 q47 95 rfl rfl) (Tropic.Step.of_zero Mist.kit q47 false q421) :);
       have q423 := (Tropic.Lin.plus Mist.kit q57 true q34 (Tropic.Pack.spot (Nat.pow 95 45)) q422 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 12))) q273 :); have q424 := (Tropic.Lin.plus _ _ _ _ _ q158 _
       (Tropic.Lin.plus _ _ _ _ _ q420 _ q423) :); have q430 := (fun (q428 : ¬Tropic.Good Mist.kit false false q6) => Tropic.Step.prod_nz Mist.kit q6 (W x) q9 (@Eq.refl ℝ q9) q428 q178 (Tropic.Step.sign_zero _ _ q182 q359) :);
       have q431 := (Tropic.Step.prod_left Mist.kit q6 q16 q42 rfl (Classical.byContradiction q430) :); have q432 := (@Iff.mpr (Tropic.Good Mist.kit true true q39) (Tropic.Good Mist.kit true true q42) (Mist.Rule.eq_sign _ _ true q173)
       (Tropic.Step.of_zero _ _ true q431) :); have q434 := (fun (q426 : ¬q36 ≤ q53) => have q427 := (@Iff.mp _ (Tropic.Good Mist.kit false false q164) (Tropic.Op.eqSub Mist.kit q39 q36) (@Tropic.Op.orElim _ _ (@And.left _ _
       (@Mist.Ultra.sub K _ v _ _ qi2)) q426) :); (Mist.Rule.bridge_np q39 q36 false (Tropic.Step.of_zero _ _ false q427) q172 q432 :) :); have q435 := (@Iff.mp _ (Tropic.Good Mist.kit true true q203) (Tropic.Op.leSub Mist.kit q36 q53)
       (Classical.byContradiction q434) :); have q441 := (fun (q425 : Tropic.Good Mist.kit false false q48) => have q436 := (Tropic.Step.prod_sign _ _ q11 q55 rfl _ false (Tropic.Step.of_zero Mist.kit q48 true q425) (@And.left _ _
       (@Mist.Abs.basic K _ v _)) :); have q437 := (@Iff.mpr (Tropic.Good Mist.kit true true q53) (Tropic.Good Mist.kit true true q55) (Mist.Rule.eq_sign _ _ true q205) q436 :); have q438 := (Tropic.Step.prod_sign Mist.kit q36 q35 q38
       (Tropic.Op.divRow Mist.kit q36 q29) true false (Mist.Rule.bridge_nn q36 q53 true q435 q437) q168 :); have q439 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q38) q162 q438 :);
       (Mist.Rule.bridge_pn q4 r false q122 (Iff.mp q123 (Classical.byContradiction q128)) (Mist.Rule.bridge_nn q4 q3 true q119 q439) :) :); have q442 := (Tropic.Step.prod_nz Mist.kit q48 (W x) q50 rfl q441 q178 :);
       have q443 := (Tropic.Step.of_zero Mist.kit q52 true (Mist.Rule.log_mul _ _ _ rfl q442) :); have q444 := (Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro Mist.kit q57 48 q52 95 rfl rfl) q443 :); have q447 := (fun
       (q445 : Tropic.Good Mist.kit true true q50) => Tropic.Step.prod_nz Mist.kit q48 (W x) q50 (@Eq.refl ℝ q50) q441 q178 (Tropic.Step.sign_zero _ _ q297 q445) :); have q448 := (Mist.Rule.bridge_lr q50 q4 false (@Iff.mp _ _
       (@Tropic.Op.leSub _ q50 q4) (@Wide.bound X K I _ v W S d r g wide u x)) q447 :); have q449 := (Tropic.Lin.ofGood _ _ true q34 true _ _ q141 q448 :); have q450 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 95 50))) q449 (Tropic.Pack.spot (Nat.pow 95 27)) q320 :); have q451 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 48))) q444 _ q450 :);
       have q452 := (Tropic.Step.prod_nz Mist.kit q48 q11 q55 rfl q441 q416 :); have q453 := (Tropic.Step.of_zero Mist.kit q56 false (Mist.Rule.log_mul _ _ _ rfl q452) :); have q454 := (Tropic.Lin.ofGood Mist.kit q57 true q34 false q56
       (Tropic.Pack.spot (Nat.pow 95 54)) (Tropic.spot_intro Mist.kit q57 54 q56 95 rfl rfl) q453 :); have q455 := (Tropic.Lin.ofGood _ _ true q34 true _ _ q148 (Mist.Rule.bridge_lr q36 q53 false q435 q172) :);
       have q456 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 51))) q455 (Tropic.Pack.spot (Nat.pow 95 54)) q454 :); have q457 := (Tropic.Lin.plus _ _ _ _ _ q451 _ (Tropic.Lin.plus _ _ _ _ _ q345 _ q456) :);
       (Tropic.Lin.finish Mist.kit q57 true q34 true (Tropic.Pack.spot (Nat.pow 95 30)) (Tropic.spot_intro Mist.kit q57 30 q34 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 0)) (Tropic.Pack.spot (Nat.pow 95 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 41)) (Tropic.Pack.spot (Nat.pow 95 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 42)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 43))
       (Tropic.Pack.spot (Nat.pow 95 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 42)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 45)) (Tropic.Pack.spot (Nat.pow 95 44)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 11)) 4)))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 12)) (Tropic.Pack.spot (Nat.pow 95 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 9)))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 46)) (Tropic.Pack.spot (Nat.pow 95 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 47))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 48))
       (Tropic.Pack.spot (Nat.pow 95 49))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 47)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 50)) (Tropic.Pack.spot (Nat.pow 95 2)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 49)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 11)) 2)))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 4)) 2)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 25)) (Tropic.Pack.spot (Nat.pow 95 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 26)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 95 27)) (Tropic.Pack.spot (Nat.pow 95 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 29)) (Tropic.Pack.spot (Nat.pow 95 28)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 23)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 30)) (Tropic.Pack.spot (Nat.pow 95 11)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 2))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 31)) (Tropic.Pack.spot (Nat.pow 95 25))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 95 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 32)) (Tropic.Pack.spot (Nat.pow 95 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 33))))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 34)) (Tropic.Pack.spot (Nat.pow 95 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 33))))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 35))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 51)) (Tropic.Pack.spot (Nat.pow 95 52)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 32)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 46)) (Tropic.Pack.spot (Nat.pow 95 41))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 95 53)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 54)) (Tropic.Pack.spot (Nat.pow 95 55))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 53)))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 52)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 55)))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 18))) (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 2))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 43)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 95 45)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 48))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 95 50))) (Tropic.Pack.spot (Nat.pow 95 27)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 29))) (Tropic.Pack.spot (Nat.pow 95 34))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 51))) (Tropic.Pack.spot (Nat.pow 95 54)))))) (Tropic.Lin.plus _ _ _ _ _ q424 _ q457) 1 (@Tropic.checked _ q57 _ 95 rfl rfl) (Mist.Rule.bridge_s q4 r false q122 q352) :) :);
       have q460 := (Mist.Rule.bridge_l q13 q9 false (Tropic.Op.maxX Mist.kit q9 q12) q459 :); have q461 := (Tropic.Lin.ofGood _ _ true q34 false _ _ q71 q460 :); have q462 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 95 8)) q461
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 12))) q273 :); have q463 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q111 _ q115) _ (Tropic.Lin.plus _ _ _ _ _ q358 _ q462) :); have q513 := (fun (q465 : q36 ≤ q53) =>
       have q473 := (fun (q466 : Tropic.Good Mist.kit false false q48) => have q467 := (Tropic.Step.prod_sign _ _ q11 q55 rfl _ false (Tropic.Step.of_zero Mist.kit q48 true q466) (@And.left _ _ (@Mist.Abs.basic K _ v _)) :);
       have q468 := (@Iff.mpr (Tropic.Good Mist.kit true true q53) (Tropic.Good Mist.kit true true q55) (Mist.Rule.eq_sign _ _ true q205) q467 :); have q469 := (Mist.Rule.bridge_nn q36 q53 true (@Iff.mp _ _
       (Tropic.Op.leSub Mist.kit q36 q53) q465) q468 :); have q470 := (Tropic.Step.prod_sign Mist.kit q36 q35 q38 (Tropic.Op.divRow Mist.kit q36 q29) true false q469 q168 :); have q471 := (@Iff.mpr (Tropic.Good Mist.kit true true q3)
       (Tropic.Good Mist.kit true true q38) q162 q470 :); (Mist.Rule.bridge_pn q4 r false q122 (Iff.mp q123 (Classical.byContradiction q128)) (Mist.Rule.bridge_nn q4 q3 true q119 q471) :) :); have q481 := (fun
       (q474 : Tropic.Good Mist.kit false false q11) => have q475 := (Tropic.Step.prod_sign _ q48 _ q55 rfl false _ (@And.left _ _ (@Mist.Abs.basic K _ v _)) (Tropic.Step.of_zero Mist.kit q11 true q474) :); have q476 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q53) (Tropic.Good Mist.kit true true q55) (Mist.Rule.eq_sign _ _ true q205) q475 :); have q477 := (Mist.Rule.bridge_nn q36 q53 true (@Iff.mp _ _ (Tropic.Op.leSub Mist.kit q36 q53) q465) q476 :);
       have q478 := (Tropic.Step.prod_sign Mist.kit q36 q35 q38 (Tropic.Op.divRow Mist.kit q36 q29) true false q477 q168 :); have q479 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q38) q162 q478 :);
       (Mist.Rule.bridge_pn q4 r false q122 (Iff.mp q123 (Classical.byContradiction q128)) (Mist.Rule.bridge_nn q4 q3 true q119 q479) :) :); have q483 := (Tropic.Step.prod_nz Mist.kit q11 (W x) q12 rfl q481 q178 :);
       have q484 := (Tropic.Step.of_zero Mist.kit q46 true (Mist.Rule.log_mul _ _ _ rfl q483) :); have q485 := (Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro Mist.kit q57 43 q46 95 rfl rfl) q484 :);
       have q486 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 0))) q130 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 43))) q485 :); have q489 := (fun (q487 : Tropic.Good Mist.kit true true q12) =>
       Tropic.Step.prod_nz Mist.kit q11 (W x) q12 (@Eq.refl ℝ q12) q481 q178 (Tropic.Step.sign_zero _ _ q212 q487) :); have q490 := (Mist.Rule.bridge_l q13 q12 false (Tropic.Op.maxY Mist.kit q9 q12) q489 :);
       have q491 := (Tropic.Lin.ofGood _ _ true q34 false _ _ (Tropic.spot_intro Mist.kit q57 45 q47 95 rfl rfl) q490 :); have q492 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 95 45)) q491 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 95 12))) q273 :); have q493 := (Tropic.Lin.plus _ _ _ _ _ q158 _ (Tropic.Lin.plus _ _ _ _ _ q486 _ q492) :); have q494 := (Tropic.Step.prod_nz Mist.kit q48 (W x) q50 rfl q473 q178 :);
       have q495 := (Tropic.Step.of_zero Mist.kit q52 true (Mist.Rule.log_mul _ _ _ rfl q494) :); have q496 := (Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro Mist.kit q57 48 q52 95 rfl rfl) q495 :); have q499 := (fun
       (q497 : Tropic.Good Mist.kit true true q50) => Tropic.Step.prod_nz Mist.kit q48 (W x) q50 (@Eq.refl ℝ q50) q473 q178 (Tropic.Step.sign_zero _ _ q297 q497) :); have q500 := (Mist.Rule.bridge_lr q50 q4 false (@Iff.mp _ _
       (@Tropic.Op.leSub _ q50 q4) (@Wide.bound X K I _ v W S d r g wide u x)) q499 :); have q501 := (Tropic.Lin.ofGood _ _ true q34 true _ _ q141 q500 :); have q502 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 95 50))) q501 (Tropic.Pack.spot (Nat.pow 95 27)) q320 :); have q503 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 48))) q496 _ q502 :); have q506 := (Mist.Rule.bridge_lr q36 q53 false
       (@Iff.mp _ _ (Tropic.Op.leSub Mist.kit q36 q53) q465) q172 :); have q507 := (Tropic.Lin.ofGood _ _ true q34 true _ _ q148 q506 :); have q511 := (fun (q482 : ¬Tropic.Good Mist.kit false false q55) =>
       have q504 := (Tropic.Step.of_zero Mist.kit q56 false (Mist.Rule.log_mul _ _ _ rfl q482) :); have q505 := (Tropic.Lin.ofGood Mist.kit q57 true q34 false q56 (Tropic.Pack.spot (Nat.pow 95 54))
       (Tropic.spot_intro Mist.kit q57 54 q56 95 rfl rfl) q504 :); have q508 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 51))) q507 (Tropic.Pack.spot (Nat.pow 95 54)) q505 :);
       have q509 := (Tropic.Lin.plus _ _ _ _ _ q503 _ (Tropic.Lin.plus _ _ _ _ _ q345 _ q508) :); (Tropic.Lin.finish Mist.kit q57 true q34 true (Tropic.Pack.spot (Nat.pow 95 30)) (Tropic.spot_intro Mist.kit q57 30 q34 95 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 0)) (Tropic.Pack.spot (Nat.pow 95 1)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 41)) (Tropic.Pack.spot (Nat.pow 95 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 95 42)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 43)) (Tropic.Pack.spot (Nat.pow 95 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 42)))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 45)) (Tropic.Pack.spot (Nat.pow 95 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 9))))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 11)) 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 95 12)) (Tropic.Pack.spot (Nat.pow 95 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 46)) (Tropic.Pack.spot
       (Nat.pow 95 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 47))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 48)) (Tropic.Pack.spot (Nat.pow 95 49))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 95 47)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 50)) (Tropic.Pack.spot (Nat.pow 95 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 49)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 11)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 95 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 4)) 2)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 25))
       (Tropic.Pack.spot (Nat.pow 95 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 26)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 27)) (Tropic.Pack.spot (Nat.pow 95 28)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 29)) (Tropic.Pack.spot (Nat.pow 95 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 23))))))
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 30)) (Tropic.Pack.spot (Nat.pow 95 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 2))))) 2)
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 31)) (Tropic.Pack.spot (Nat.pow 95 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 18))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 32)) (Tropic.Pack.spot (Nat.pow 95 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 33))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 34)) (Tropic.Pack.spot (Nat.pow 95 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 33))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 35))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 51)) (Tropic.Pack.spot (Nat.pow 95 52))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 32))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 46)) (Tropic.Pack.spot (Nat.pow 95 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 53)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 54)) (Tropic.Pack.spot (Nat.pow 95 55))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 53))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 52)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 95 55)))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 18))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 2))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 43)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 45)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 12))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 48))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 50))) (Tropic.Pack.spot (Nat.pow 95 27)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 29))) (Tropic.Pack.spot (Nat.pow 95 34))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 51))) (Tropic.Pack.spot (Nat.pow 95 54))))))
       (Tropic.Lin.plus _ _ _ _ _ q493 _ q509) 1 (@Tropic.checked _ q57 _ 95 rfl rfl) (Mist.Rule.bridge_s q4 r false q122 q352) :) :); (Tropic.Step.prod_nz Mist.kit q48 q11 q55 (@Eq.refl ℝ q55) q473 q481
       (Classical.byContradiction q511) :) :); have q514 := (Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.sub K _ v _ _ qi2)) q513 :); have q515 := (@Iff.mp _ (Tropic.Good Mist.kit false false q164)
       (Tropic.Op.eqSub Mist.kit q39 q36) q514 :); have q519 := (fun (q464 : Tropic.Good Mist.kit false false q16) => have q516 := (Tropic.Step.prod_sign _ q6 _ q42 rfl false _ (@And.left _ _ (@Mist.Abs.basic K _ v _))
       (Tropic.Step.of_zero Mist.kit q16 true q464) :); have q517 := (@Iff.mpr (Tropic.Good Mist.kit true true q39) (Tropic.Good Mist.kit true true q42) (Mist.Rule.eq_sign _ _ true q173) q516 :); (Mist.Rule.bridge_np q39 q36 false
       (Tropic.Step.of_zero _ _ false q515) q172 q517 :) :); have q520 := (Tropic.Step.prod_nz Mist.kit q16 (W x) q19 rfl q519 q178 :); have q521 := (Tropic.Step.of_zero Mist.kit q21 true (Mist.Rule.log_mul _ _ _ rfl q520) :);
       have q522 := (Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro Mist.kit q57 15 q21 95 rfl rfl) q521 :); have q532 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 15))) q522 (Tropic.Pack.spot
       (Nat.pow 95 20)) q531 :); have q540 := (fun (q537 : Tropic.Good Mist.kit true true q19) => Tropic.Step.prod_nz Mist.kit q16 (W x) q19 (@Eq.refl ℝ q19) q519 q178 (Tropic.Step.sign_zero _ _ q538 q537) :);
       have q541 := (Tropic.Lin.ofGood _ _ true q34 true _ _ q83 (Mist.Rule.bridge_lr q19 q24 false q536 q540) :); have q542 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 22))) q541 (Tropic.Pack.spot
       (Nat.pow 95 27)) q320 :); have q543 := (Tropic.Step.of_zero Mist.kit q41 false (Mist.Rule.bridge_eq _ _ q515) :); have q544 := (Tropic.Lin.ofGood Mist.kit q57 true q34 false q41 (Tropic.Pack.spot (Nat.pow 95 36))
       (Tropic.spot_intro Mist.kit q57 36 q41 95 rfl rfl) q543 :); have q545 := (Tropic.Step.prod_nz Mist.kit q6 q16 q42 rfl q354 q519 :); have q546 := (Tropic.Step.of_zero Mist.kit q43 false (Mist.Rule.log_mul _ _ _ rfl q545) :);
       have q547 := (Tropic.Lin.ofGood Mist.kit q57 true q34 false q43 (Tropic.Pack.spot (Nat.pow 95 39)) (Tropic.spot_intro Mist.kit q57 39 q43 95 rfl rfl) q546 :); have q548 := (Tropic.Lin.plus Mist.kit q57 true q34 (Tropic.Pack.spot
       (Nat.pow 95 36)) q544 (Tropic.Pack.spot (Nat.pow 95 39)) q547 :); have q549 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q532 _ q542) _ (Tropic.Lin.plus _ _ _ _ _ q345 _ q548) :);
       (Tropic.Lin.finish Mist.kit q57 true q34 true (Tropic.Pack.spot (Nat.pow 95 30)) (@Tropic.spot_intro _ _ 30 _ 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 0)) (Tropic.Pack.spot (Nat.pow 95 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 3)) (Tropic.Pack.spot (Nat.pow 95 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 6)) (Tropic.Pack.spot
          (Nat.pow 95 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 8)) (Tropic.Pack.spot (Nat.pow 95 7)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 95 11)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 12)) (Tropic.Pack.spot (Nat.pow 95 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 13)) (Tropic.Pack.spot (Nat.pow 95 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 14))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 15)) (Tropic.Pack.spot (Nat.pow 95 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 95 17)) (Tropic.Pack.spot (Nat.pow 95 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 18))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 2))
          (Tropic.Pack.spot (Nat.pow 95 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 20)) (Tropic.Pack.spot (Nat.pow 95 21)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 19)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 22)) (Tropic.Pack.spot (Nat.pow 95 21))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 95 16)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 11)) 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 4)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 95 25)) (Tropic.Pack.spot (Nat.pow 95 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 26)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 27))
          (Tropic.Pack.spot (Nat.pow 95 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 26))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 29)) (Tropic.Pack.spot (Nat.pow 95 28)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 23)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 30)) (Tropic.Pack.spot (Nat.pow 95 11))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 95 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 31)) (Tropic.Pack.spot (Nat.pow 95 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 18))))))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 32)) (Tropic.Pack.spot (Nat.pow 95 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 33)))) (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 34)) (Tropic.Pack.spot (Nat.pow 95 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 33))))) (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 95 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 35))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 36))
          (Tropic.Pack.spot (Nat.pow 95 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 37))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 3)) (Tropic.Pack.spot (Nat.pow 95 13))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 95 38))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 39)) (Tropic.Pack.spot (Nat.pow 95 40))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 95 38))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 37)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 40)))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 95 18))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 6))))
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 15)))
          (Tropic.Pack.spot (Nat.pow 95 20))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 22))) (Tropic.Pack.spot (Nat.pow 95 27)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 95 29))) (Tropic.Pack.spot (Nat.pow 95 34))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 36)) (Tropic.Pack.spot (Nat.pow 95 39)))))) (Tropic.Lin.plus _ _ _ _ _ q463 _ q549) 0 (@Tropic.checked _ q57 _ 95 rfl rfl)
          (Mist.Rule.bridge_s q4 r false q122 q352) :)
     exact Classical.byContradiction q551)
  apply robust i k (c k) (fun j => -c i j) (small k) (fun j => by (set_option backward.isDefEq.respectTransparency false in
                                                                   rename_i qi1 _
                                                                   let q2 := DFunLike.coe v (-c i j)
                                                                   have q3 := Mist.Rule.eq_log _ _ (@Mist.Abs.neg K qi1 v (c i j))
                                                                   let q4 := Tropic.Step.one Mist.kit
                                                                   let q5 := Real.log q2
                                                                   let q6 := DFunLike.coe v (c i j)
                                                                   let q7 := Real.log q6
                                                                   let q8 := Tropic.Op.sub Mist.kit (Real.log q4) q7
                                                                   let q9 : (Tropic.Basis Mist.kit) := { base := 11, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) q5) fun h => q5)
                                                                                                           (Tropic.fork Mist.kit 2 (fun h => Real.log q4) (Tropic.fork Mist.kit 3 (fun h => q8) fun h => q7)) }
                                                                   have q10 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q9 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q9 4 q7 11 rfl rfl) q3
                                                                   have q11 := Tropic.spot_intro Mist.kit q9 2 (Real.log q4) 11 rfl rfl
                                                                   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q9 3 q8 11 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q9 4 q7 11 rfl rfl) _ _ q11 (Tropic.Op.subRow Mist.kit
                                                                     (Real.log q4) q7)
                                                                   have q13 := Tropic.Lin.rzNeg Mist.kit q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 11 2)))) q12
                                                                   have q14 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzNeg _ _ _ q10)
                                                                   have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q9 0 _ 11 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q9 1 q5 11 rfl rfl) _ _ q11 (Tropic.Op.subRow Mist.kit
                                                                     (Real.log q4) q5)
                                                                   have q16 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q14)
                                                                   have q22 := fun (q20 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q6)) => @Iff.mp (q6 < 1) _ (Tropic.Op.ltNot Mist.kit q6 q4) (small i j) (@Iff.mpr _ _
                                                                     (@Tropic.Op.leSub _ q4 q6) q20)
                                                                   let q23 := g i x * DFunLike.coe L (h j) - h j x * DFunLike.coe L (g i)
                                                                   let q24 := DFunLike.coe v q23
                                                                   have q25 := @And.left (0 ≤ q24) (q24 = 0 ↔ q23 = 0) (@Mist.Abs.basic K qi1 v q23)
                                                                   have q26 := Tropic.Step.inv_good Mist.kit (DFunLike.coe v D) (Tropic.Op.inv Mist.kit (DFunLike.coe v D)) rfl true false
                                                                   have q27 := Iff.mpr q26 (@And.left _ _ (@Mist.Abs.basic K _ v _))
                                                                   let q28 := Tropic.Op.div Mist.kit q24 (DFunLike.coe v D)
                                                                   have q29 := Tropic.Step.prod_sign Mist.kit q24 (Tropic.Op.inv Mist.kit (DFunLike.coe v D)) q28 (Tropic.Op.divRow Mist.kit q24 (DFunLike.coe v D)) false false q25 q27
                                                                   have q30 := Mist.Rule.eq_sign q6 q28 false (@Mist.Abs.div K qi1 v q23 D)
                                                                   have q31 := @Iff.mpr (Tropic.Good Mist.kit true false q6) (Tropic.Good Mist.kit true false q28) q30 q29
                                                                   have q33 := Tropic.spot_intro Mist.kit q9 0 (Tropic.Op.sub Mist.kit (Real.log q4) q5) 11 rfl rfl
                                                                   have q39 := fun (q1 : ¬q2 < 1) => have q18 := (fun (q17 : ¬Tropic.Op.le Mist.kit q4 q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot _ q2 q4) q17) :); have q19 := (@Iff.mp _
                                                                     (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q2)) (Tropic.Op.leSub Mist.kit q4 q2) (Classical.byContradiction q18) :);
                                                                     have q32 := (Mist.Rule.bridge_lr q4 q2 false q19 (Mist.Rule.bridge_pn q4 q6 false q22 q31) :); have q34 := (Tropic.Lin.plus _ _ _ _ _ q16 (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofGood _ _ true q8 true _ _ q33 q32) :); have q37 := (fun (q35 : Tropic.Good Mist.kit true true q6) =>
                                                                     have q36 := (Mist.Rule.bridge_nn q4 q2 true q19 (@Iff.mpr _ _ (@Mist.Rule.eq_sign q2 q6 _ (@Mist.Abs.neg K qi1 v (c i j))) q35) :);
                                                                     (Mist.Rule.bridge_pn q4 q6 false q22 q31 q36 :) :); (Tropic.Lin.finish Mist.kit q9 true q8 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl)
                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                                                                                            (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus
                                                                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                                                                                            (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                            (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))))) (Tropic.Pack.swap
                                                                                                                            (Tropic.Pack.spot (Nat.pow 11 0)))) q34 0 (@Tropic.checked _ q9 _ 11 rfl rfl)
                                                                                                                            (Mist.Rule.bridge_s q4 q6 false q22 q37) :)
                                                                   exact Classical.byContradiction q39)) x L hL
  · intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c]
    field_simp
    dsimp [D]
    ring
  · intro j
    simp only [map_add, map_smul, smul_eq_mul, c]
    field_simp
    dsimp [D]
    ring

set_option maxHeartbeats 4000000 in
/-- For all small perturbations (in unit sections), transversality and separation. -/
theorem perturb (hm : ∀ j, h j ∈ S) (hb : ∀ j x, v (h j x) * W x ≤ 1)
    (f : J → X → K) (fm : ∀ j, f j ∈ S)
    (near : ∀ j x, v (f j x - h j x) * W x ≤ r ^ 8) :
    Clear test f ∧ Separates v W d (r ^ 8) f := by
  have hr := cov.pos
  have hs := cov.small
  have fb (j x) : v (f j x) * W x ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1 qi2
                                             let q2 := DFunLike.coe v (f j x)
                                             let q3 := Tropic.Step.one Mist.kit
                                             have q4 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log r)
                                             let q5 := Tropic.Op.pow Mist.kit r 8
                                             let q6 := DFunLike.coe v (f j x - h j x)
                                             let q7 := Tropic.Op.mul Mist.kit q6 (W x)
                                             let q8 := Real.log q7
                                             let q9 := Real.log q2
                                             let q10 := Tropic.Op.add Mist.kit q9 (Real.log (W x))
                                             let q11 := Tropic.Op.mul Mist.kit q2 (W x)
                                             let q12 := Real.log q11
                                             let q13 := Tropic.Op.sub Mist.kit q10 q12
                                             let q14 := Tropic.Op.sub Mist.kit q12 (Real.log q3)
                                             let q15 := DFunLike.coe v (h j x)
                                             let q16 := Real.log q15
                                             let q17 := Tropic.Op.add Mist.kit q16 (Real.log (W x))
                                             let q18 := Tropic.Op.mul Mist.kit q15 (W x)
                                             let q19 := Real.log q18
                                             let q20 := Tropic.Op.sub Mist.kit q17 q19
                                             let q21 := Real.log q6
                                             let q22 := Tropic.Op.add Mist.kit q21 (Real.log (W x))
                                             let q23 := Tropic.Op.sub Mist.kit q22 q8
                                             let q24 := Tropic.Op.sub Mist.kit q21 q9
                                             let q25 : (Tropic.Basis Mist.kit) := { base := 55, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h =>
                                                                                      Real.log r) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit q8 (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => q8) fun h =>
                                                                                      Tropic.Op.sub Mist.kit (Real.log q3) (Real.log r)))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log q3) (Tropic.fork Mist.kit 6
                                                                                      (fun h => q9) fun h => Real.log (W x))) (Tropic.fork Mist.kit 8 (fun h => q10) (Tropic.fork Mist.kit 9 (fun h => q13) fun h => q12))))
                                                                                      (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => q14) fun h => q16) (Tropic.fork Mist.kit 13 (fun h => q17)
                                               (Tropic.fork Mist.kit 14 (fun h => q20) fun h => q19))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit q19 (Real.log q3)) (Tropic.fork Mist.kit 17 (fun h =>
                                               Tropic.Op.sub Mist.kit q9 q16) fun h => q21)) (Tropic.fork Mist.kit 19 (fun h => q22) (Tropic.fork Mist.kit 20 (fun h => q23) fun h => q24)))) }
                                             have q26 := Tropic.spot_intro Mist.kit q25 4 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log r)) 55 rfl rfl
                                             have q27 := Tropic.spot_intro Mist.kit q25 1 (Real.log r) 55 rfl rfl
                                             have q28 := Tropic.spot_intro Mist.kit q25 5 (Real.log q3) 55 rfl rfl
                                             have q29 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q26 _ _ q27 _ _ q28 q4)
                                             have q30 := Tropic.spot_intro Mist.kit q25 0 (Real.log q5) 55 rfl rfl
                                             have q31 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q25 2 _ 55 rfl rfl) _ _ q30 _ _ (Tropic.spot_intro Mist.kit q25 3 q8 55 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log q5))
                                             have q32 := Tropic.Lin.rzPlus _ _ _ q31 _ (Tropic.Lin.rzTimes _ _ _ q29 8)
                                             have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 55 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 55 rfl rfl) 1 8
                                               (@Mist.Rule.log_pow r 8))) _ q32
                                             have q34 := Tropic.Step.of_zero Mist.kit (Real.log q3) true Real.log_one
                                             have q35 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q28 q34) 8
                                             have q36 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q33) _ q35
                                             have q37 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q5)) (Tropic.Op.leSub Mist.kit q7 q5) (near j x)
                                             have q41 := Tropic.spot_intro Mist.kit q25 7 (Real.log (W x)) 55 rfl rfl
                                             have q42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q25 6 q9 55 rfl rfl) _ _ q41 _ _ (Tropic.spot_intro Mist.kit q25 8 q10 55 rfl rfl) rfl
                                             have q43 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q25 9 q13 55 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 10 q12 55 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 8 q10 55 rfl rfl)
                                               (Tropic.Op.subRow Mist.kit q10 q12)
                                             have q44 := Tropic.Lin.radd Mist.kit q25 q14 (Tropic.Pack.spot (Nat.pow 55 11)) (Tropic.spot_intro Mist.kit q25 11 q14 55 rfl rfl) (Real.log q3) (Tropic.Pack.spot (Nat.pow 55 5)) q28 q12
                                               (Tropic.Pack.spot (Nat.pow 55 10)) (Tropic.spot_intro Mist.kit q25 10 q12 55 rfl rfl) (Tropic.Op.subRow Mist.kit q12 (Real.log q3))
                                             have q45 := Tropic.Lin.rzNeg Mist.kit q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 11)) (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 55 10)))) q44
                                             have q46 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q43) _ q45
                                             have q47 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q25 14 q20 55 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 15 q19 55 rfl rfl) _ _
                                               (Tropic.spot_intro Mist.kit q25 13 q17 55 rfl rfl) (Tropic.Op.subRow Mist.kit q17 q19)
                                             have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 q16 _ (@Tropic.spot_intro _ q25 12 q16 55 rfl rfl) _ _ q41 q17 _
                                               (@Tropic.spot_intro _ q25 13 q17 55 rfl rfl) rfl)) _ q47
                                             have q49 := Tropic.spot_intro Mist.kit q25 16 (Tropic.Op.sub Mist.kit q19 (Real.log q3)) 55 rfl rfl
                                             have q50 := Tropic.Lin.radd _ _ _ _ q49 _ _ q28 _ _ (Tropic.spot_intro Mist.kit q25 15 q19 55 rfl rfl) (Tropic.Op.subRow Mist.kit q19 (Real.log q3))
                                             have q51 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q25 17 _ 55 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 12 q16 55 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 6 q9 55 rfl rfl)
                                               (Tropic.Op.subRow Mist.kit q9 q16)
                                             have q52 := Tropic.Lin.rzPlus _ _ _ q48 _ (Tropic.Lin.rzPlus _ _ _ q50 _ q51)
                                             have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q42 _ q46) _ q52
                                             have q61 := fun (q59 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit q3 r)) => @Iff.mp (r < 1) _ (Tropic.Op.ltNot Mist.kit r q3) hs (@Iff.mpr _ _ (@Tropic.Op.leSub _ q3 r)
                                               (@Tropic.Step.sign_cover _ _ q59))
                                             have q62 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) r
                                             have q63 := @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q62 hr
                                             have q65 := fun (q58 : ¬Tropic.Good Mist.kit true false q3) => Mist.Rule.bridge_np q3 r false (Classical.byContradiction q61) q63 (Tropic.Step.sign_cover _ _ q58)
                                             have q67 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (W x)
                                             have q69 := fun (q66 : ¬Tropic.Good Mist.kit true false (W x)) => @Iff.mp (0 < W x) (¬Tropic.Good Mist.kit true true (W x)) q67 (weight_pos cov x) (Tropic.Step.sign_cover _ _ q66)
                                             have q75 := fun (q73 : Tropic.Good Mist.kit false false (W x)) => @Iff.mp (0 < W x) (¬Tropic.Good Mist.kit true true (W x)) q67 (weight_pos cov x) (Tropic.Step.of_zero Mist.kit (W x) true q73)
                                             have q89 := @Iff.mp (q15 * W x ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q18 q3)) (Tropic.Op.leSub Mist.kit q18 q3) (hb j x)
                                             have q91 := Tropic.Step.prod_sign _ q15 _ q18 rfl false _ (@And.left _ _ (@Mist.Abs.basic K _ v _)) (Classical.byContradiction q69)
                                             have q102 := Mist.Rule.bridge_np q3 r false (Classical.byContradiction q61) q63
                                             have q109 := Tropic.Step.prod_sign _ q6 _ q7 rfl false _ (@And.left _ _ (@Mist.Abs.basic K _ v _)) (Classical.byContradiction q69)
                                             have q113 := Mist.Rule.bridge_l q3 r false (Classical.byContradiction q61) q63
                                             have q114 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 4)) (Tropic.Lin.ofGood _ _ true q8 false _ _ q26 q113) 8
                                             have q117 := Tropic.Lin.radd Mist.kit q25 q23 (Tropic.Pack.spot (Nat.pow 55 20)) (Tropic.spot_intro Mist.kit q25 20 q23 55 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 55 3))
                                               (Tropic.spot_intro Mist.kit q25 3 q8 55 rfl rfl) q22 (Tropic.Pack.spot (Nat.pow 55 19)) (Tropic.spot_intro Mist.kit q25 19 q22 55 rfl rfl) (Tropic.Op.subRow Mist.kit q22 q8)
                                             have q118 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q25 21 q24 55 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 6 q9 55 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 18 q21 55 rfl rfl)
                                               (Tropic.Op.subRow Mist.kit q21 q9)
                                             have q119 := Tropic.Lin.rzNeg Mist.kit q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 21)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 55 18)))) q118
                                             have q120 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 q21 _ (@Tropic.spot_intro _ q25 18 q21 55 rfl rfl) _ _ q41 q22 _
                                               (@Tropic.spot_intro _ q25 19 q22 55 rfl rfl) rfl)) _ (Tropic.Lin.rzPlus _ _ _ q117 _ q119)
                                             have q121 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q42 _ q46) _ q120
                                             have q122 := Tropic.Step.of_zero Mist.kit (Real.log q3) false Real.log_one
                                             have q136 := fun (q1 : ¬q2 * W x ≤ 1) => have q57 := (fun (q55 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q11 q3) q55) :);
                                               have q72 := (fun (q54 : Tropic.Good Mist.kit false false q2) => have q70 := (Tropic.Step.prod_sign _ _ _ q11 rfl _ _ (Tropic.Step.of_zero Mist.kit q2 true q54)
                                               (Classical.byContradiction q69) :); (Mist.Rule.bridge_pn q11 q3 false q57 (Classical.byContradiction q65) q70 :) :); have q76 := (Tropic.Step.prod_nz Mist.kit q2 (W x) q11 rfl q72 q75 :);
                                               have q77 := (Tropic.Step.of_zero Mist.kit q13 false (Mist.Rule.log_mul _ _ _ rfl q76) :); have q78 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _
                                               (Tropic.spot_intro Mist.kit q25 9 q13 55 rfl rfl) q77 :); have q79 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q53) (Tropic.Pack.spot (Nat.pow 55 9)) q78 :);
                                               have q98 := (fun (q95 : Tropic.Good Mist.kit true true q2) => have q96 := (Tropic.Step.prod_sign _ _ _ q11 rfl _ _ q95 (Classical.byContradiction q69) :); (Mist.Rule.bridge_pn q11 q3 false q57
                                               (Classical.byContradiction q65) q96 :) :); have q104 := (fun (q40 : q2 ≤ q15) => have q81 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q15))
                                               (Tropic.Op.leSub Mist.kit q2 q15) q40 :); have q85 := (fun (q80 : Tropic.Good Mist.kit false false q15) => have q82 := (Mist.Rule.bridge_nn q2 q15 true q81
                                               (Tropic.Step.of_zero Mist.kit q15 true q80) :); have q83 := (Tropic.Step.prod_sign Mist.kit q2 (W x) q11 (@Eq.refl ℝ q11) true false q82 (Classical.byContradiction q69) :);
                                               (Mist.Rule.bridge_pn q11 q3 false q57 (Classical.byContradiction q65) q83 :) :); have q86 := (Tropic.Step.prod_nz Mist.kit q15 (W x) q18 rfl q85 q75 :);
                                               have q87 := (Tropic.Step.of_zero Mist.kit q20 true (Mist.Rule.log_mul _ _ _ rfl q86) :); have q88 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _
                                               (Tropic.spot_intro Mist.kit q25 14 q20 55 rfl rfl) q87 :); have q93 := (fun (q90 : Tropic.Good Mist.kit true true q18) => Tropic.Step.prod_nz Mist.kit q15 (W x) q18 (@Eq.refl ℝ q18) q85 q75
                                               (Tropic.Step.sign_zero _ _ q91 q90) :); have q94 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q49 (Mist.Rule.bridge_lr q18 q3 false q89 q93) :);
                                               have q99 := (Tropic.Lin.ofGood _ _ true q14 true _ _ (@Tropic.spot_intro _ q25 17 _ 55 rfl rfl) (Mist.Rule.bridge_lr q2 q15 false q81 q98) :); have q100 := (Tropic.Lin.plus _ _ _ _
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))) q94 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 17))) q99 :); have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 55 14))) q88 _ q100 :); (Tropic.Lin.finish Mist.kit q25 true q14 true (Tropic.Pack.spot (Nat.pow 55 11)) (Tropic.spot_intro Mist.kit q25 11 q14 55 rfl rfl) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 10)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 11)) (Tropic.Pack.spot (Nat.pow 55 5)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 12))
                                               (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot
                                               (Nat.pow 55 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.spot
                                               (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 17)) (Tropic.Pack.spot (Nat.pow 55 12)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 6))))))) (Tropic.Pack.spot (Nat.pow 55 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14))) (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 17)))))) (Tropic.Lin.plus _ _ _ _ _ q79 _ q101) 0 (@Tropic.checked _ q25 _ 55 rfl rfl)
                                               (Mist.Rule.bridge_s q11 q3 false q57 q102) :) :); have q105 := (Tropic.Op.orElim _ _ (@And.right _ _ (@And.right _ _ (@Mist.Ultra.sub K _ v _ _ qi2))) q104 :); have q106 := (@Iff.mp _
                                               (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q6 q2)) (Tropic.Op.eqSub Mist.kit q6 q2) q105 :); have q108 := (fun (q39 : Tropic.Good Mist.kit false false q6) =>
                                               Mist.Rule.bridge_np q6 q2 false (Tropic.Step.of_zero _ _ false q106) q98 (Tropic.Step.of_zero Mist.kit q6 true q39) :); have q111 := (fun (q38 : Tropic.Good Mist.kit true true q7) =>
                                               Tropic.Step.prod_nz Mist.kit q6 (W x) q7 (@Eq.refl ℝ q7) q108 q75 (Tropic.Step.sign_zero _ _ q109 q38) :); have q112 := (Tropic.Lin.ofGood _ _ true q8 true _ _
                                               (@Tropic.spot_intro _ q25 2 _ 55 rfl rfl) (Mist.Rule.bridge_lr q7 q5 false q37 q111) :); have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 55 2))) q112 _ q114 :); have q123 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 9)) q78 (Tropic.Pack.spot (Nat.pow 55 5)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q28 q122) :);
                                               have q124 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q121) _ q123 :); have q126 := (Tropic.Step.prod_nz Mist.kit q6 (W x) q7 rfl q108 q75 :);
                                               have q127 := (Tropic.Step.of_zero Mist.kit q23 true (Mist.Rule.log_mul _ _ _ rfl q126) :); have q128 := (Tropic.Lin.ofGood Mist.kit q25 true q14 true q23 (Tropic.Pack.spot (Nat.pow 55 20))
                                               (Tropic.spot_intro Mist.kit q25 20 q23 55 rfl rfl) q127 :); have q129 := (Tropic.Step.of_zero Mist.kit q24 false (Mist.Rule.bridge_eq _ _ q106) :);
                                               have q130 := (Tropic.Lin.ofGood Mist.kit q25 true q14 false q24 (Tropic.Pack.spot (Nat.pow 55 21)) (Tropic.spot_intro Mist.kit q25 21 q24 55 rfl rfl) q129 :);
                                               have q131 := (Tropic.Lin.plus Mist.kit q25 true q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 20))) q128 (Tropic.Pack.spot (Nat.pow 55 21)) q130 :); have q134 := (fun
                                               (q116 : Tropic.Good Mist.kit true true q8) => have q125 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro Mist.kit q25 3 q8 55 rfl rfl) q116 :); have q132 := (Tropic.Lin.plus _ _ _ _
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))) q125 _ q131 :); (Tropic.Lin.finish Mist.kit q25 true q14 true (Tropic.Pack.spot (Nat.pow 55 11))
                                               (Tropic.spot_intro Mist.kit q25 11 q14 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6))
                                               (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 55 9)) (Tropic.Pack.spot (Nat.pow 55 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 55 11)) (Tropic.Pack.spot (Nat.pow 55 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 55 18)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 55 20)) (Tropic.Pack.spot (Nat.pow 55 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 55 21)) (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 18)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 9))
                                               (Tropic.Pack.spot (Nat.pow 55 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 20)))
                                               (Tropic.Pack.spot (Nat.pow 55 21))))) (Tropic.Lin.plus _ _ _ _ _ q124 _ q132) 0 (@Tropic.checked _ q25 _ 55 rfl rfl) (Mist.Rule.bridge_s q11 q3 false q57 q102) :) :);
                                               (Tropic.Lin.finish Mist.kit q25 true q8 true (Tropic.Pack.spot (Nat.pow 55 3)) (@Tropic.spot_intro _ _ 3 _ 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 1)) 8)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 2)) (Tropic.Pack.spot (Nat.pow 55 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 3)))) (Tropic.Pack.times (Tropic.Pack.swap
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 4)) (Tropic.Pack.spot (Nat.pow 55 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5))))) 8))) (Tropic.Pack.times
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 5))) 8)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 2))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 4)) 8)))
                                                  (Tropic.Lin.plus _ _ _ _ _ q36 _ q115) 0 (@Tropic.checked _ q25 _ 55 rfl rfl) q134 :)
                                             exact Classical.byContradiction q136)
  have good (x) (L) (hL : L ∈ test x) :
      ∃ j, r ^ 4 < max (v (f j x) * W x) (v (L (f j)) * W x) := by
    obtain ⟨j, hj⟩ := cov.sharp wide robust x L hL
    have hd := cov.first x L hL (f j - h j) (S.sub_mem (fm j) (hm j)) (r ^ 8)
      (pow_pos hr _) (near j)
    rw [map_sub] at hd
    exact ⟨j, by (set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1 qi2
                  let q2 := DFunLike.coe v (f j x)
                  let q3 := DFunLike.coe v (DFunLike.coe L (f j))
                  have q5 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log r)
                  let q6 := Tropic.Op.mul Mist.kit q3 (W x)
                  let q7 := Tropic.Op.mul Mist.kit q2 (W x)
                  let q8 := Tropic.Op.sup Mist.kit q7 q6
                  let q9 := Tropic.Op.pow Mist.kit r 4
                  let q10 := DFunLike.coe v (DFunLike.coe L (h j))
                  let q11 := Tropic.Op.mul Mist.kit q10 (W x)
                  let q12 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) (Real.log (W x))) (Real.log q11)
                  let q13 := DFunLike.coe v (h j x)
                  let q14 := Tropic.Op.mul Mist.kit q13 (W x)
                  let q15 := Tropic.Op.sup Mist.kit q14 q11
                  let q16 := Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q9)
                  let q17 := Tropic.Op.pow Mist.kit r 8
                  let q18 := Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log r)
                  let q19 := DFunLike.coe v (DFunLike.coe L (f j) - DFunLike.coe L (h j))
                  let q20 := Tropic.Op.mul Mist.kit q19 (W x)
                  let q21 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log (W x))) (Real.log q20)
                  let q22 := Tropic.Op.div Mist.kit q17 r
                  let q23 := DFunLike.coe v (f j x - h j x)
                  let q24 := Tropic.Op.mul Mist.kit q23 (W x)
                  let q25 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q13) (Real.log (W x))) (Real.log q14)
                  let q26 : (Tropic.Basis Mist.kit) := { base := 71, env := Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3)
                                                           (Tropic.fork Mist.kit 1 (fun h => Real.log (W x)) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log (W x)))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit
                                                           (Tropic.Op.add Mist.kit (Real.log q3) (Real.log (W x))) (Real.log q6)) (Tropic.fork Mist.kit 4 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q6))))
                                                           (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q8) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q9)) fun h => Real.log q9))
                                                           (Tropic.fork Mist.kit 9 (fun h => Real.log q10) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q10) (Real.log (W x))) fun h => q12)))) (Tropic.fork Mist.kit 17
                                                           (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 12 (fun h => Real.log q11) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q11)) fun h =>
                                                           Real.log q15)) (Tropic.fork Mist.kit 15 (fun h => q16) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q10)) fun h => Real.log r)))
                                                           (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 18 (fun h => Real.log q17) (Tropic.fork Mist.kit 19 (fun h => q18) fun h => Real.log (Tropic.Step.one Mist.kit)))
                                                           (Tropic.fork Mist.kit 21 (fun h => Real.log q19) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit (Real.log q19) (Real.log (W x))) fun h => q21)))))
                                                           (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 24 (fun h => Real.log q20) (Tropic.fork Mist.kit 25 (fun h => Real.log
                    (Tropic.Op.inv Mist.kit r)) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q17) (Real.log (Tropic.Op.inv Mist.kit r))) (Tropic.fork Mist.kit 28 (fun h =>
                    Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q17) (Real.log (Tropic.Op.inv Mist.kit r))) (Real.log q22)) fun h => Real.log q22))) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 30 (fun h =>
                    Tropic.Op.sub Mist.kit (Real.log q20) (Real.log q22)) (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q19)) fun h => Real.log q23)) (Tropic.fork Mist.kit 33 (fun h =>
                    Tropic.Op.add Mist.kit (Real.log q23) (Real.log (W x))) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q23) (Real.log (W x))) (Real.log q24)) fun h => Real.log q24))))
                    (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 38 (Tropic.fork Mist.kit 36 (fun h => Tropic.Op.sub Mist.kit (Real.log q24) (Real.log q17)) (Tropic.fork Mist.kit 37 (fun h => Real.log q13) fun h => Tropic.Op.add Mist.kit
                    (Real.log q13) (Real.log (W x)))) (Tropic.fork Mist.kit 39 (fun h => q25) (Tropic.fork Mist.kit 40 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q14)))) (Tropic.fork Mist.kit 44
                    (Tropic.fork Mist.kit 42 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q23)) (Tropic.fork Mist.kit 43 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log (W x))))
                    (Tropic.fork Mist.kit 46 (Tropic.fork Mist.kit 45 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (W x))) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 47 (fun h =>
                    Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q13)))))) }
                  have q27 := Tropic.spot_intro Mist.kit q26 17 (Real.log r) 71 rfl rfl
                  have q28 := Tropic.spot_intro Mist.kit q26 20 (Real.log (Tropic.Step.one Mist.kit)) 71 rfl rfl
                  have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q26 19 q18 71 rfl rfl) _ _ q27 _ _ q28 q5
                  have q30 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q29) 3
                  have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 18 _ 71 rfl rfl) _ _ (@Tropic.spot_intro _ _ 17 _ 71 rfl rfl) 1 8 (@Mist.Rule.log_pow r 8))) _ q30
                  have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 8 _ 71 rfl rfl) _ _ (@Tropic.spot_intro _ _ 17 _ 71 rfl rfl) 1 4 (@Mist.Rule.log_pow r 4)) _ q31
                  have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 9 _ 71 rfl rfl) _ _ (@Tropic.spot_intro _ q26 1 _ 71 rfl rfl) _ _ (@Tropic.spot_intro _ q26 10 _ 71 rfl rfl) rfl) _
                    (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 q12 _ (@Tropic.spot_intro _ q26 11 q12 71 rfl rfl) _ _ (@Tropic.spot_intro _ q26 12 _ 71 rfl rfl) _ _ (@Tropic.spot_intro _ q26 10 _ 71 rfl rfl)
                    (@Tropic.Op.subRow _ _ _)))
                  have q34 := Tropic.spot_intro Mist.kit q26 13 (Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q11)) 71 rfl rfl
                  have q35 := Tropic.spot_intro Mist.kit q26 12 (Real.log q11) 71 rfl rfl
                  have q36 := Tropic.spot_intro Mist.kit q26 14 (Real.log q15) 71 rfl rfl
                  have q37 := Tropic.Op.subRow Mist.kit (Real.log q15) (Real.log q11)
                  have q38 := Tropic.spot_intro Mist.kit q26 8 (Real.log q9) 71 rfl rfl
                  have q39 := Tropic.Op.subRow Mist.kit (Real.log q15) (Real.log q9)
                  have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q26 15 q16 71 rfl rfl) _ _ q38 _ _ q36 q39
                  have q41 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q34 _ _ q35 _ _ q36 q37) _ (Tropic.Lin.rzNeg _ _ _ q40)
                  have q42 := Tropic.Lin.rzPlus _ _ _ q32 _ (Tropic.Lin.rzPlus _ _ _ q33 _ q41)
                  have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q26 q21 _ (@Tropic.spot_intro _ q26 23 q21 71 rfl rfl) _ _ (@Tropic.spot_intro _ q26 24 _ 71 rfl rfl) _ _ (@Tropic.spot_intro _ q26 22 _ 71 rfl rfl)
                    (@Tropic.Op.subRow _ _ _)) _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 25 _ 71 rfl rfl) _ _ q27 _ _ (@Tropic.spot_intro _ q26 26 _ 71 rfl rfl) (@Mist.Rule.log_inv r)))
                  have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 21 _ 71 rfl rfl) _ _ (@Tropic.spot_intro _ q26 1 _ 71 rfl rfl) _ _
                    (@Tropic.spot_intro _ q26 22 _ 71 rfl rfl) rfl)) _ q43
                  have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 18 _ 71 rfl rfl) _ _ (@Tropic.spot_intro _ q26 25 _ 71 rfl rfl) _ _ (@Tropic.spot_intro _ q26 27 _ 71 rfl rfl) rfl) _
                    (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 28 _ 71 rfl rfl) _ _ (@Tropic.spot_intro _ q26 29 _ 71 rfl rfl) _ _ (@Tropic.spot_intro _ q26 27 _ 71 rfl rfl) (@Tropic.Op.subRow _ _ _)))
                  have q46 := Tropic.spot_intro Mist.kit q26 29 (Real.log q22) 71 rfl rfl
                  have q47 := Tropic.spot_intro Mist.kit q26 30 (Tropic.Op.sub Mist.kit (Real.log q20) (Real.log q22)) 71 rfl rfl
                  have q48 := Tropic.spot_intro Mist.kit q26 24 (Real.log q20) 71 rfl rfl
                  have q49 := Tropic.Op.subRow Mist.kit (Real.log q20) (Real.log q22)
                  have q50 := Tropic.spot_intro Mist.kit q26 9 (Real.log q10) 71 rfl rfl
                  have q51 := Tropic.spot_intro Mist.kit q26 31 (Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q19)) 71 rfl rfl
                  have q52 := Tropic.spot_intro Mist.kit q26 21 (Real.log q19) 71 rfl rfl
                  have q53 := Tropic.Op.subRow Mist.kit (Real.log q10) (Real.log q19)
                  have q54 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q47 _ _ q46 _ _ q48 q49) _ (Tropic.Lin.radd _ _ _ _ q51 _ _ q52 _ _ q50 q53)
                  have q55 := Tropic.Lin.rzPlus _ _ _ q44 _ (Tropic.Lin.rzPlus _ _ _ q45 _ q54)
                  have q56 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q42 _ q55)
                  have q57 := Tropic.spot_intro Mist.kit q26 26 (Tropic.Step.zero Mist.kit) 71 rfl rfl
                  have q58 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                  have q59 := Tropic.Lin.plus _ _ _ _ _ q56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 26))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q57 q58)
                  have q60 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one
                  have q61 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q28 q60) 3
                  let q64 := Tropic.Op.sub Mist.kit q15 q9
                  have q66 := fun (q63 : Tropic.Good Mist.kit true true q64) => Iff.mp (Tropic.Op.ltNot Mist.kit q9 q15) hj (@Iff.mpr _ _ (@Tropic.Op.leSub _ q15 q9) q63)
                  have q72 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (W x)
                  have q74 := fun (q71 : ¬Tropic.Good Mist.kit true false (W x)) => @Iff.mp (0 < W x) (¬Tropic.Good Mist.kit true true (W x)) q72 (weight_pos cov x) (Tropic.Step.sign_cover _ _ q71)
                  have q75 := Tropic.Step.prod_sign _ q3 _ q6 rfl false _ (@And.left _ _ (@Mist.Abs.basic K _ v _)) (Classical.byContradiction q74)
                  have q76 := Mist.Rule.bridge_nn q8 q6 false (Tropic.Op.maxY Mist.kit q7 q6) q75
                  let q79 := Tropic.Op.sub Mist.kit q15 q14
                  have q82 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 43 _ 71 rfl rfl) _ _ (@Tropic.spot_intro _ q26 1 _ 71 rfl rfl) _ _
                    (@Tropic.spot_intro _ q26 44 _ 71 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 45 _ 71 rfl rfl) _ _ (@Tropic.spot_intro _ q26 46 _ 71 rfl rfl) _ _ (@Tropic.spot_intro _ q26 44 _ 71 rfl rfl)
                    (@Tropic.Op.subRow _ _ _))
                  have q83 := Tropic.spot_intro Mist.kit q26 47 (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q7)) 71 rfl rfl
                  have q84 := Tropic.spot_intro Mist.kit q26 46 (Real.log q7) 71 rfl rfl
                  have q85 := Tropic.spot_intro Mist.kit q26 6 (Real.log q8) 71 rfl rfl
                  have q86 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log q7)
                  have q87 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q83 _ _ q84 _ _ q85 q86)
                  have q88 := Tropic.spot_intro Mist.kit q26 7 (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q9)) 71 rfl rfl
                  have q89 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log q9)
                  have q90 := Tropic.Lin.rzPlus _ _ _ q87 _ (Tropic.Lin.radd _ _ _ _ q88 _ _ q38 _ _ q85 q89)
                  have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 37 _ 71 rfl rfl) _ _ (@Tropic.spot_intro _ q26 1 _ 71 rfl rfl) _ _ (@Tropic.spot_intro _ q26 38 _ 71 rfl rfl) rfl) _
                    (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 q25 _ (@Tropic.spot_intro _ q26 39 q25 71 rfl rfl) _ _ (@Tropic.spot_intro _ q26 40 _ 71 rfl rfl) _ _ (@Tropic.spot_intro _ q26 38 _ 71 rfl rfl)
                    (@Tropic.Op.subRow _ _ _)))
                  have q92 := Tropic.spot_intro Mist.kit q26 37 (Real.log q13) 71 rfl rfl
                  have q93 := Tropic.spot_intro Mist.kit q26 43 (Real.log q2) 71 rfl rfl
                  have q94 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q13)
                  have q95 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q26 48 _ 71 rfl rfl) _ _ q92 _ _ q93 q94
                  have q96 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q40) _ (Tropic.Lin.rzNeg _ _ _ q95)
                  have q97 := Tropic.spot_intro Mist.kit q26 41 (Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q14)) 71 rfl rfl
                  have q98 := Tropic.spot_intro Mist.kit q26 40 (Real.log q14) 71 rfl rfl
                  have q99 := Tropic.Op.subRow Mist.kit (Real.log q15) (Real.log q14)
                  have q100 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q97 _ _ q98 _ _ q36 q99) _ q96
                  have q101 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q82 _ q90) _ (Tropic.Lin.rzPlus _ _ _ q91 _ q100)
                  let q104 := Tropic.Op.sub Mist.kit q2 q13
                  have q115 := fun (q113 : Tropic.Good Mist.kit false false (W x)) => @Iff.mp (0 < W x) (¬Tropic.Good Mist.kit true true (W x)) q72 (weight_pos cov x) (Tropic.Step.of_zero Mist.kit (W x) true q113)
                  have q120 := Tropic.Step.prod_sign _ q2 _ q7 rfl false _ (@And.left _ _ (@Mist.Abs.basic K _ v _)) (Classical.byContradiction q74)
                  have q128 := Tropic.Lin.rscale _ _ _ _ q38 _ _ q27 _ _ (Mist.Rule.log_pow r 4)
                  have q129 := Tropic.Lin.rzPlus _ _ _ q128 _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 32 _ 71 rfl rfl) _ _ (@Tropic.spot_intro _ q26 1 _ 71 rfl rfl) _ _
                    (@Tropic.spot_intro _ q26 33 _ 71 rfl rfl) rfl))
                  have q130 := Tropic.spot_intro Mist.kit q26 18 (Real.log q17) 71 rfl rfl
                  have q131 := Tropic.Lin.rscale _ _ _ _ q130 _ _ q27 _ _ (Mist.Rule.log_pow r 8)
                  have q132 := Tropic.spot_intro Mist.kit q26 36 (Tropic.Op.sub Mist.kit (Real.log q24) (Real.log q17)) 71 rfl rfl
                  have q133 := Tropic.spot_intro Mist.kit q26 35 (Real.log q24) 71 rfl rfl
                  have q134 := Tropic.Op.subRow Mist.kit (Real.log q24) (Real.log q17)
                  have q135 := Tropic.Lin.radd _ _ _ _ q132 _ _ q130 _ _ q133 q134
                  have q136 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q131) _ q135
                  have q137 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 34 _ 71 rfl rfl) _ _ (@Tropic.spot_intro _ q26 35 _ 71 rfl rfl) _ _ (@Tropic.spot_intro _ q26 33 _ 71 rfl rfl)
                    (@Tropic.Op.subRow _ _ _)) _ q136
                  have q138 := Tropic.spot_intro Mist.kit q26 32 (Real.log q23) 71 rfl rfl
                  have q139 := Tropic.Op.subRow Mist.kit (Real.log q13) (Real.log q23)
                  have q140 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q26 42 _ 71 rfl rfl) _ _ q138 _ _ q92 q139
                  have q141 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q40) _ q140
                  have q142 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q97 _ _ q98 _ _ q36 q99) _ q141
                  have q143 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q26 _ (@Tropic.Lin.rzTimes _ q26 _ (Tropic.Lin.rzNeg _ _ _ q29) 4) _ q91) _ q142
                  have q144 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q129 _ q137) _ q143
                  have q161 := fun (q159 : ¬Tropic.Good Mist.kit true false q64) => Iff.mp (Tropic.Op.ltNot Mist.kit q9 q15) hj (@Iff.mpr _ _ (@Tropic.Op.leSub _ q15 q9) (@Tropic.Step.sign_cover _ q64 q159))
                  have q163 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) r
                  have q164 := Tropic.Step.inv_good Mist.kit r (Tropic.Op.inv Mist.kit r) rfl true true
                  have q165 := Tropic.Step.inv_good Mist.kit r (Tropic.Op.inv Mist.kit r) rfl false false
                  let q173 := DFunLike.coe v (DFunLike.coe L (h j))
                  let q174 := DFunLike.coe v (DFunLike.coe L (f j) - DFunLike.coe L (h j))
                  let q176 := Tropic.Op.sub Mist.kit q3 q10
                  let q192 := Tropic.Op.sub Mist.kit q10 q19
                  have q206 := fun (q202 : Tropic.Good Mist.kit false false q17) => have q203 := (@Iff.mp (Tropic.Good Mist.kit false false q17) (Tropic.Good Mist.kit false false r) (Tropic.Step.pow_zero_link Mist.kit r q17 7 rfl) q202 :);
                    have q204 := (Iff.mp q164 (Tropic.Step.of_zero _ _ true (Iff.mpr q165 q203)) :); (@Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q163 hr q204 :)
                  have q209 := fun (q207 : Tropic.Good Mist.kit false false (Tropic.Op.inv Mist.kit r)) => @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q163 hr (Iff.mp q164 (Tropic.Step.of_zero _ _ true q207))
                  have q210 := Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.divRow Mist.kit q17 r) q206 q209
                  have q211 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q17 r) q210
                  have q212 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q17) (Real.log (Tropic.Op.inv Mist.kit r))) (Real.log q22)) false q211
                  have q213 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro _ q26 28 _ 71 rfl rfl) q212
                  have q215 := Tropic.Step.prod_sign _ q19 _ q20 rfl false _ (@And.left _ _ (@Mist.Abs.basic K _ v _)) (Classical.byContradiction q74)
                  have q224 := Tropic.Op.ltNot Mist.kit r (Tropic.Step.one Mist.kit)
                  have q225 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) r
                  have q227 := fun (q223 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) r)) => have q226 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit
                    (Tropic.Step.one Mist.kit) r)) q225 q223 :); (@Iff.mp (r < 1) _ q224 hs q226 :)
                  have q228 := @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q163 hr
                  have q229 := Mist.Rule.bridge_s (Tropic.Step.one Mist.kit) r false q227 q228
                  let q250 := Tropic.Op.sub Mist.kit q13 q23
                  have q260 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q24 q17)) (Tropic.Op.leSub Mist.kit q24 q17) (near j x)
                  have q262 := Tropic.Step.prod_sign _ q23 _ q24 rfl false _ (@And.left _ _ (@Mist.Abs.basic K _ v _)) (Classical.byContradiction q74)
                  have q266 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q28 q60) 4
                  have q294 := Tropic.spot_intro Mist.kit q26 48 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q13)) 71 rfl rfl
                  have q307 := Tropic.spot_intro Mist.kit q26 34 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q23) (Real.log (W x))) (Real.log q24)) 71 rfl rfl
                  have q366 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 0 _ 71 rfl rfl) _ _ (@Tropic.spot_intro _ q26 1 _ 71 rfl rfl) _ _
                    (@Tropic.spot_intro _ q26 2 _ 71 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 3 _ 71 rfl rfl) _ _ (@Tropic.spot_intro _ q26 4 _ 71 rfl rfl) _ _ (@Tropic.spot_intro _ q26 2 _ 71 rfl rfl)
                    (@Tropic.Op.subRow _ _ _))
                  have q367 := Tropic.spot_intro Mist.kit q26 5 (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q6)) 71 rfl rfl
                  have q368 := Tropic.spot_intro Mist.kit q26 4 (Real.log q6) 71 rfl rfl
                  have q369 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log q6)
                  have q370 := Tropic.Lin.radd _ _ _ _ q367 _ _ q368 _ _ q85 q369
                  have q371 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q370) _ (Tropic.Lin.radd _ _ _ _ q88 _ _ q38 _ _ q85 q89)
                  have q372 := Tropic.spot_intro Mist.kit q26 0 (Real.log q3) 71 rfl rfl
                  have q373 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q10)
                  have q374 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q26 16 _ 71 rfl rfl) _ _ q50 _ _ q372 q373
                  have q375 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q40) _ (Tropic.Lin.rzNeg _ _ _ q374)
                  have q376 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q34 _ _ q35 _ _ q36 q37) _ q375
                  have q377 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q366 _ q371) _ (Tropic.Lin.rzPlus _ _ _ q33 _ q376)
                  have q378 := Tropic.spot_intro Mist.kit q26 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log (W x))) (Real.log q6)) 71 rfl rfl
                  have q417 := fun (q1 : ¬r ^ 4 < max (q2 * W x) (q3 * W x)) => have q69 := (fun (q68 : ¬Tropic.Op.le Mist.kit q8 q9) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot _ q9 q8) q68) :); have q70 := (@Iff.mp _
                    (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q9)) (Tropic.Op.leSub Mist.kit q8 q9) (Classical.byContradiction q69) :); have q77 := (fun (q67 : ¬Tropic.Good Mist.kit true false q9) =>
                    Mist.Rule.bridge_np q8 q9 true q70 q67 q76 :); have q168 := (fun (q162 : Tropic.Good Mist.kit true true q9) => have q166 := (Iff.mpr q165 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link _ r q9 3 rfl)
                    (@Tropic.Step.sign_zero _ q9 (Classical.byContradiction q77) q162)) :); (@Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q163 hr (Iff.mp q164 (Tropic.Step.of_zero _ _ true q166)) :) :);
                    have q169 := (Mist.Rule.bridge_l q15 q9 false (Classical.byContradiction q161) q168 :); have q170 := (Tropic.Lin.ofGood _ _ true q18 false _ _ (Tropic.spot_intro Mist.kit q26 15 q16 71 rfl rfl) q169 :); have q282 := (fun
                    (q127 : Tropic.Good Mist.kit true true q8) => have q185 := (fun (q183 : ¬Tropic.Good Mist.kit true true q6) => Mist.Rule.bridge_np q8 q6 false (Tropic.Op.maxY Mist.kit q7 q6) q183 q127 :);
                    have q186 := (Tropic.Step.sign_zero _ _ q75 (Classical.byContradiction q185) :); have q188 := (fun (q182 : ¬Tropic.Good Mist.kit false false q3) => Tropic.Step.prod_nz Mist.kit q3 (W x) q6
                    (@Eq.refl ℝ q6) q182 q115 q186 :); have q189 := (Tropic.Step.of_zero Mist.kit q3 true (Classical.byContradiction q188) :); have q231 := (fun (q146 : ¬Tropic.Good Mist.kit false false q79) =>
                    have q149 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp _ _ _ q146) :); have q151 := (fun (q147 : Tropic.Good Mist.kit false false q10) => have q148 := (Tropic.Step.prod_sign _ _ _ q11 rfl _ _
                    (Tropic.Step.of_zero Mist.kit q10 true q147) (Classical.byContradiction q74) :); (Mist.Rule.bridge_pn q15 q9 false q66 (Classical.byContradiction q77) (Mist.Rule.bridge_nn q15 q11 true q149 q148) :) :);
                    have q152 := (Tropic.Step.prod_nz Mist.kit q10 (W x) q11 rfl q151 q115 :); have q153 := (Tropic.Step.of_zero Mist.kit q12 false (Mist.Rule.log_mul _ _ _ rfl q152) :); have q154 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _
                    (Tropic.spot_intro Mist.kit q26 11 q12 71 rfl rfl) q153 :); have q155 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp _ _ _ q146) :); have q156 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q15)
                    (Real.log q11)) true q155 :); have q157 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 11)) q154 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 13))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q34 q156) :);
                    have q158 := (Tropic.Lin.plus _ _ _ _ _ q59 _ (Tropic.Lin.plus _ _ _ _ _ q61 _ q157) :); have q181 := (fun (q178 : Tropic.Good Mist.kit true true q10) => have q179 := (Tropic.Step.prod_sign _ _ _ q11 rfl _ _ q178
                    (Classical.byContradiction q74) :); (Mist.Rule.bridge_pn q15 q9 false q66 (Classical.byContradiction q77) (Mist.Rule.bridge_nn q15 q11 true q149 q179) :) :); have q191 := (fun (q172 : ¬q173 ≤ q174) =>
                    have q175 := (Tropic.Op.orElim _ _ (@And.left _ _ (@And.right _ _ (@Mist.Ultra.sub K _ v _ _ qi2))) q172 :); have q177 := (@Iff.mp _ (Tropic.Good Mist.kit false false q176) (Tropic.Op.eqSub Mist.kit q3 q10) q175 :);
                    (Mist.Rule.bridge_np q3 q10 false (Tropic.Step.of_zero _ _ false q177) q181 q189 :) :); have q193 := (@Iff.mp _ (Tropic.Good Mist.kit true true q192) (Tropic.Op.leSub Mist.kit q10 q19)
                    (Classical.byContradiction q191) :); have q197 := (fun (q171 : Tropic.Good Mist.kit false false q19) => have q194 := (Mist.Rule.bridge_nn q10 q19 true q193 (Tropic.Step.of_zero Mist.kit q19 true q171) :);
                    have q195 := (Tropic.Step.prod_sign Mist.kit q10 (W x) q11 (@Eq.refl ℝ q11) true false q194 (Classical.byContradiction q74) :); (Mist.Rule.bridge_pn q15 q9 false q66 (Classical.byContradiction q77)
                    (Mist.Rule.bridge_nn q15 q11 true q149 q195) :) :); have q198 := (Tropic.Step.prod_nz Mist.kit q19 (W x) q20 rfl q197 q115 :); have q199 := (Tropic.Step.of_zero Mist.kit q21 true (Mist.Rule.log_mul _ _ _ rfl q198) :);
                    have q200 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro Mist.kit q26 23 q21 71 rfl rfl) q199 :); have q201 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 15)) q170 (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 71 23))) q200 :); have q217 := (fun (q214 : Tropic.Good Mist.kit true true q20) => Tropic.Step.prod_nz Mist.kit q19 (W x) q20 (@Eq.refl ℝ q20) q197 q115
                    (Tropic.Step.sign_zero _ _ q215 q214) :); have q218 := (Mist.Rule.bridge_lr q20 q22 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q20 q22) hd) q217 :); have q219 := (Tropic.Lin.ofGood _ _ true q18 true _ _ q51
                    (Mist.Rule.bridge_lr q10 q19 false q193 q181) :); have q220 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 30))) (Tropic.Lin.ofGood _ _ true q18 true _ _ q47 q218) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 71 31))) q219 :); have q221 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 28)) q213 _ q220 :); have q222 := (Tropic.Lin.plus _ _ _ _ _ q158 _
                    (Tropic.Lin.plus _ _ _ _ _ q201 _ q221) :); (Tropic.Lin.finish Mist.kit q26 true q18 true (Tropic.Pack.spot (Nat.pow 71 19)) (Tropic.spot_intro Mist.kit q26 19 q18 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                    (Nat.pow 71 17)) 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 17)) 8))))
                    (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 19)) (Tropic.Pack.spot (Nat.pow 71 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))))) 3)))
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 9)) (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 10)))) (Tropic.Pack.swap
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 11)) (Tropic.Pack.spot (Nat.pow 71 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 71 13)) (Tropic.Pack.spot (Nat.pow 71 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 15))
                    (Tropic.Pack.spot (Nat.pow 71 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 14)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 21))
                    (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 23)) (Tropic.Pack.spot (Nat.pow 71 24)))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 25)) (Tropic.Pack.spot (Nat.pow 71 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 71 26))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 18)) (Tropic.Pack.spot (Nat.pow 71 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 27))))
                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 28)) (Tropic.Pack.spot (Nat.pow 71 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 27)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 30)) (Tropic.Pack.spot (Nat.pow 71 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 24)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 31))
                    (Tropic.Pack.spot (Nat.pow 71 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 9)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 26)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 71 20))) 3) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 15))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 23)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 28)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 30))) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 71 31))))))) q222 2 (@Tropic.checked _ q26 _ 71 rfl rfl) q229 :) :); have q232 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q231) :); have q239 := (fun
                    (q236 : Tropic.Good Mist.kit true true q13) => have q237 := (Tropic.Step.prod_sign _ _ _ q14 rfl _ _ q236 (Classical.byContradiction q74) :); (Mist.Rule.bridge_pn q15 q9 false q66 (Classical.byContradiction q77)
                    (Mist.Rule.bridge_nn q15 q14 true q232 q237) :) :); have q243 := (fun (q241 : ¬Tropic.Good Mist.kit true true q7) => Mist.Rule.bridge_np q8 q7 false (Tropic.Op.maxX Mist.kit q7 q6) q241 q127 :);
                    have q244 := (Tropic.Step.sign_zero _ _ q120 (Classical.byContradiction q243) :); have q246 := (fun (q240 : ¬Tropic.Good Mist.kit false false q2) => Tropic.Step.prod_nz Mist.kit q2 (W x) q7
                    (@Eq.refl ℝ q7) q240 q115 q244 :); have q247 := (Tropic.Step.of_zero Mist.kit q2 true (Classical.byContradiction q246) :); have q249 := (fun (q233 : ¬q13 ≤ q23) => have q234 := (Tropic.Op.orElim _ _ (@And.left _ _
                    (@And.right _ _ (@Mist.Ultra.sub K _ v _ _ qi2))) q233 :); have q235 := (@Iff.mp _ (Tropic.Good Mist.kit false false q104) (Tropic.Op.eqSub Mist.kit q2 q13) q234 :); (Mist.Rule.bridge_np q2 q13 false
                    (Tropic.Step.of_zero _ _ false q235) q239 q247 :) :); have q251 := (@Iff.mp _ (Tropic.Good Mist.kit true true q250) (Tropic.Op.leSub Mist.kit q13 q23) (Classical.byContradiction q249) :); have q255 := (fun
                    (q145 : Tropic.Good Mist.kit false false q23) => have q252 := (Mist.Rule.bridge_nn q13 q23 true q251 (Tropic.Step.of_zero Mist.kit q23 true q145) :); have q253 := (Tropic.Step.prod_sign Mist.kit q13 (W x) q14
                    (@Eq.refl ℝ q14) true false q252 (Classical.byContradiction q74) :); (Mist.Rule.bridge_pn q15 q9 false q66 (Classical.byContradiction q77) (Mist.Rule.bridge_nn q15 q14 true q232 q253) :) :);
                    have q256 := (Tropic.Step.prod_nz Mist.kit q23 (W x) q24 rfl q255 q115 :); have q257 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q23) (Real.log (W x))) (Real.log q24)) true
                    (Mist.Rule.log_mul _ _ _ rfl q256) :); have q258 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro _ q26 34 _ 71 rfl rfl) q257 :); have q259 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q144)
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 34))) q258 :); have q264 := (fun (q261 : Tropic.Good Mist.kit true true q24) => Tropic.Step.prod_nz Mist.kit q23 (W x) q24 (@Eq.refl ℝ q24) q255 q115
                    (Tropic.Step.sign_zero _ _ q262 q261) :); have q265 := (Tropic.Lin.ofGood _ _ true q18 true _ _ q132 (Mist.Rule.bridge_lr q24 q17 false q260 q264) :); have q267 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 71 36))) q265 _ q266 :); have q271 := (fun (q268 : Tropic.Good Mist.kit false false q13) => have q269 := (Tropic.Step.prod_sign _ _ _ q14 rfl _ _ (Tropic.Step.of_zero Mist.kit q13 true q268)
                    (Classical.byContradiction q74) :); (Mist.Rule.bridge_pn q15 q9 false q66 (Classical.byContradiction q77) (Mist.Rule.bridge_nn q15 q14 true q232 q269) :) :); have q272 := (Tropic.Step.prod_nz Mist.kit q13
                    (W x) q14 rfl q271 q115 :); have q273 := (Tropic.Step.of_zero Mist.kit q25 false (Mist.Rule.log_mul _ _ _ rfl q272) :); have q274 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _
                    (Tropic.spot_intro Mist.kit q26 39 q25 71 rfl rfl) q273 :); have q275 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q231) :); have q276 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q15)
                    (Real.log q14)) true q275 :); have q277 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 39)) q274 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 41))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q97 q276) :);
                    have q278 := (Tropic.Lin.ofGood _ _ true q18 true _ _ (@Tropic.spot_intro _ q26 42 _ 71 rfl rfl) (Mist.Rule.bridge_lr q13 q23 false q251 q239) :); have q279 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                    (Nat.pow 71 15)) q170 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 42))) q278 :); have q280 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q259 _ q267) _ (Tropic.Lin.plus _ _ _ _ _ q277 _ q279) :);
                    (Tropic.Lin.finish Mist.kit q26 true q18 true (Tropic.Pack.spot (Nat.pow 71 19)) (Tropic.spot_intro Mist.kit q26 19 q18 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 17)) 4))) (Tropic.Pack.swap
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 32)) (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 33)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 71 34)) (Tropic.Pack.spot (Nat.pow 71 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 33)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                    (Nat.pow 71 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 17)) 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 36)) (Tropic.Pack.spot (Nat.pow 71 18)))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 35))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 19)) (Tropic.Pack.spot
                    (Nat.pow 71 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))))) 4) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 37)) (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 71 38)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 39)) (Tropic.Pack.spot (Nat.pow 71 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 38)))))))
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 41)) (Tropic.Pack.spot (Nat.pow 71 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 14)))) (Tropic.Pack.plus (Tropic.Pack.swap
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 15)) (Tropic.Pack.spot (Nat.pow 71 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 71 42)) (Tropic.Pack.spot (Nat.pow 71 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 37)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 34)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 71 36))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 39)) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 71 41)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 42)))))) q280 3 (@Tropic.checked _ q26 _ 71 rfl rfl) q229 :) :);
                    have q283 := (Tropic.Lin.ofGood _ _ true q16 true _ _ q88 (Mist.Rule.bridge_lr q8 q9 false q70 q282) :); have q322 := (fun (q78 : Tropic.Good Mist.kit false false q79) => have q110 := (fun
                    (q106 : Tropic.Good Mist.kit true true q13) => have q107 := (Tropic.Step.prod_sign _ _ _ q14 rfl _ _ q106 (Classical.byContradiction q74) :); have q108 := (Mist.Rule.bridge_nn q15 q14 true
                    (Tropic.Step.of_zero _ _ true q78) q107 :); (Mist.Rule.bridge_pn q15 q9 false q66 (Classical.byContradiction q77) q108 :) :); have q288 := (fun (q284 : Tropic.Good Mist.kit false false q13) =>
                    have q285 := (Tropic.Step.prod_sign _ _ _ q14 rfl _ _ (Tropic.Step.of_zero Mist.kit q13 true q284) (Classical.byContradiction q74) :); have q286 := (Mist.Rule.bridge_nn q15 q14 true
                    (Tropic.Step.of_zero _ _ true q78) q285 :); (Mist.Rule.bridge_pn q15 q9 false q66 (Classical.byContradiction q77) q286 :) :); have q289 := (Tropic.Step.prod_nz Mist.kit q13 (W x) q14 rfl q288 q115 :);
                    have q290 := (Tropic.Step.of_zero Mist.kit q25 false (Mist.Rule.log_mul _ _ _ rfl q289) :); have q291 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro Mist.kit q26 39 q25 71 rfl rfl) q290 :);
                    have q292 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 7))) q283 (Tropic.Pack.spot (Nat.pow 71 39)) q291 :); have q293 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
                    (Real.log q15) (Real.log q14)) true (Mist.Rule.bridge_eq _ _ q78) :); have q299 := (fun (q81 : ¬q13 ≤ q23) => have q103 := (Tropic.Op.orElim _ _ (@And.left _ _ (@And.right _ _ (@Mist.Ultra.sub K _ v _ _ qi2))) q81 :);
                    have q105 := (@Iff.mp _ (Tropic.Good Mist.kit false false q104) (Tropic.Op.eqSub Mist.kit q2 q13) q103 :); have q112 := (fun (q102 : Tropic.Good Mist.kit false false q2) => Mist.Rule.bridge_np q2 q13 false
                    (Tropic.Step.of_zero _ _ false q105) q110 (Tropic.Step.of_zero Mist.kit q2 true q102) :); have q116 := (Tropic.Step.prod_nz Mist.kit q2 (W x) q7 rfl q112 q115 :); have q117 := (Tropic.Step.of_zero Mist.kit
                    (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (W x))) (Real.log q7)) true (Mist.Rule.log_mul _ _ _ rfl q116) :); have q118 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _
                    (@Tropic.spot_intro _ q26 45 _ 71 rfl rfl) q117 :); have q122 := (fun (q119 : Tropic.Good Mist.kit true true q7) => Tropic.Step.prod_nz Mist.kit q2 (W x) q7 (@Eq.refl ℝ q7) q112 q115
                    (Tropic.Step.sign_zero _ _ q120 q119) :); have q123 := (Mist.Rule.bridge_l q8 q7 false (Tropic.Op.maxX Mist.kit q7 q6) q122 :); have q124 := (Tropic.Lin.ofGood _ _ true q16 false _ _ q83 q123 :);
                    have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 45))) q118 (Tropic.Pack.spot (Nat.pow 71 47)) q124 :); have q126 := (Tropic.Lin.plus _ _ _ _ _
                    (Tropic.Lin.ofZero _ _ true q16 _ q101) _ q125 :); have q295 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q13)) false (Mist.Rule.bridge_eq _ _ q105) :);
                    have q296 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 41))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q97 q293) (Tropic.Pack.spot (Nat.pow 71 48))
                    (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q294 q295) :); have q297 := (Tropic.Lin.plus _ _ _ _ _ q126 _ (Tropic.Lin.plus _ _ _ _ _ q292 _ q296) :); (Tropic.Lin.finish Mist.kit q26 true q16 true (Tropic.Pack.spot
                    (Nat.pow 71 15)) (Tropic.spot_intro Mist.kit q26 15 q16 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 71 43)) (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 44))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 45)) (Tropic.Pack.spot
                    (Nat.pow 71 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 44))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 47)) (Tropic.Pack.spot (Nat.pow 71 46)))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 7)) (Tropic.Pack.spot (Nat.pow 71 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 6))))))
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 37)) (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 38)))) (Tropic.Pack.swap
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 39)) (Tropic.Pack.spot (Nat.pow 71 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 38)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 71 41)) (Tropic.Pack.spot (Nat.pow 71 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 71 15)) (Tropic.Pack.spot (Nat.pow 71 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 48)) (Tropic.Pack.spot
                    (Nat.pow 71 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 43))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 45))) (Tropic.Pack.spot (Nat.pow 71 47)))) (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 7))) (Tropic.Pack.spot (Nat.pow 71 39))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 41))) (Tropic.Pack.spot
                    (Nat.pow 71 48))))) q297 0 (@Tropic.checked _ q26 _ 71 rfl rfl) (Mist.Rule.bridge_s q15 q9 false q66 q168) :) :); have q300 := (@Iff.mp _ (Tropic.Good Mist.kit true true q250) (Tropic.Op.leSub Mist.kit q13 q23)
                    (Classical.byContradiction q299) :); have q305 := (fun (q80 : Tropic.Good Mist.kit false false q23) => have q301 := (Mist.Rule.bridge_nn q13 q23 true q300 (Tropic.Step.of_zero Mist.kit q23 true q80) :);
                    have q302 := (Tropic.Step.prod_sign Mist.kit q13 (W x) q14 (@Eq.refl ℝ q14) true false q301 (Classical.byContradiction q74) :); have q303 := (Mist.Rule.bridge_nn q15 q14 true (Tropic.Step.of_zero _ _ true q78) q302 :);
                    (Mist.Rule.bridge_pn q15 q9 false q66 (Classical.byContradiction q77) q303 :) :); have q308 := (Tropic.Step.prod_nz Mist.kit q23 (W x) q24 rfl q305 q115 :); have q309 := (Tropic.Step.of_zero Mist.kit
                    (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q23) (Real.log (W x))) (Real.log q24)) true (Mist.Rule.log_mul _ _ _ rfl q308) :); have q310 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q144)
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 34))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q307 q309) :); have q313 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro Mist.kit q26 39 q25 71 rfl rfl) q290 :);
                    have q314 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 39)) q313 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 41))) (@Tropic.Lin.ofGood _ q26 _ q18 _ _ _ q97 q293) :);
                    have q315 := (Tropic.Lin.ofGood _ _ true q18 true _ _ (@Tropic.spot_intro _ q26 42 _ 71 rfl rfl) (Mist.Rule.bridge_lr q13 q23 false q300 q110) :); have q316 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                    (Nat.pow 71 15)) q170 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 42))) q315 :); have q319 := (fun (q306 : ¬Tropic.Good Mist.kit true true q24) => have q311 := (Tropic.Lin.ofGood _ _ true q18 true _ _ q132
                    (Mist.Rule.bridge_lr q24 q17 false q260 q306) :); have q312 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 36))) q311 _ q266 :); have q317 := (Tropic.Lin.plus _ _ _ _ _
                    (Tropic.Lin.plus _ _ _ _ _ q310 _ q312) _ (Tropic.Lin.plus _ _ _ _ _ q314 _ q316) :); (Tropic.Lin.finish Mist.kit q26 true q18 true (Tropic.Pack.spot (Nat.pow 71 19)) (Tropic.spot_intro Mist.kit q26 19 q18 71 rfl rfl)
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                    (Tropic.Pack.spot (Nat.pow 71 17)) 4))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 32)) (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 33))))))
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 34)) (Tropic.Pack.spot (Nat.pow 71 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 33)))) (Tropic.Pack.plus (Tropic.Pack.swap
                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 17)) 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 71 36)) (Tropic.Pack.spot (Nat.pow 71 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 35))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 71 19)) (Tropic.Pack.spot (Nat.pow 71 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))))) 4) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 37))
                    (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 38)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 39)) (Tropic.Pack.spot (Nat.pow 71 40)))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 38))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 41)) (Tropic.Pack.spot (Nat.pow 71 40))) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 71 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 15)) (Tropic.Pack.spot (Nat.pow 71 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 14)))))
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 42)) (Tropic.Pack.spot (Nat.pow 71 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 37)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 34))))
                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 36))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 39))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 41)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 42)))))) q317 3 (@Tropic.checked _ q26 _ 71 rfl rfl) q229 :) :);
                    have q320 := (Tropic.Step.sign_zero _ _ q262 (Classical.byContradiction q319) :); (Tropic.Step.prod_nz Mist.kit q23 (W x) q24 (@Eq.refl ℝ q24) q305 q115 q320 :) :); have q323 := (Tropic.Step.of_zero _ _ true
                    (Tropic.Op.maxComp _ _ _ q322) :); have q326 := (fun (q62 : Tropic.Good Mist.kit false false q10) => have q324 := (Tropic.Step.prod_sign _ _ _ q11 rfl _ _ (Tropic.Step.of_zero Mist.kit q10 true q62)
                    (Classical.byContradiction q74) :); (Mist.Rule.bridge_pn q15 q9 false q66 (Classical.byContradiction q77) (Mist.Rule.bridge_nn q15 q11 true q323 q324) :) :); have q327 := (Tropic.Step.prod_nz Mist.kit q10
                    (W x) q11 rfl q326 q115 :); have q328 := (Tropic.Step.of_zero Mist.kit q12 false (Mist.Rule.log_mul _ _ _ rfl q327) :); have q329 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _
                    (Tropic.spot_intro Mist.kit q26 11 q12 71 rfl rfl) q328 :); have q330 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp _ _ _ q322) :); have q331 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q15)
                    (Real.log q11)) true q330 :); have q332 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 11)) q329 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 13))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q34 q331) :);
                    have q333 := (Tropic.Lin.plus _ _ _ _ _ q59 _ (Tropic.Lin.plus _ _ _ _ _ q61 _ q332) :); have q341 := (fun (q338 : Tropic.Good Mist.kit true true q10) => have q339 := (Tropic.Step.prod_sign _ _ _ q11 rfl _ _ q338
                    (Classical.byContradiction q74) :); (Mist.Rule.bridge_pn q15 q9 false q66 (Classical.byContradiction q77) (Mist.Rule.bridge_nn q15 q11 true q323 q339) :) :); have q362 := (fun
                    (q4 : Tropic.Good Mist.kit false false q3) => have q343 := (fun (q335 : ¬q173 ≤ q174) => have q336 := (Tropic.Op.orElim _ _ (@And.left _ _ (@And.right _ _ (@Mist.Ultra.sub K _ v _ _ qi2))) q335 :);
                    have q337 := (@Iff.mp _ (Tropic.Good Mist.kit false false q176) (Tropic.Op.eqSub Mist.kit q3 q10) q336 :); (Mist.Rule.bridge_np q3 q10 false (Tropic.Step.of_zero _ _ false q337) q341
                    (Tropic.Step.of_zero Mist.kit q3 true q4) :) :); have q344 := (@Iff.mp _ (Tropic.Good Mist.kit true true q192) (Tropic.Op.leSub Mist.kit q10 q19) (Classical.byContradiction q343) :); have q348 := (fun
                    (q334 : Tropic.Good Mist.kit false false q19) => have q345 := (Mist.Rule.bridge_nn q10 q19 true q344 (Tropic.Step.of_zero Mist.kit q19 true q334) :); have q346 := (Tropic.Step.prod_sign Mist.kit q10 (W x) q11
                    (@Eq.refl ℝ q11) true false q345 (Classical.byContradiction q74) :); (Mist.Rule.bridge_pn q15 q9 false q66 (Classical.byContradiction q77) (Mist.Rule.bridge_nn q15 q11 true q323 q346) :) :);
                    have q349 := (Tropic.Step.prod_nz Mist.kit q19 (W x) q20 rfl q348 q115 :); have q350 := (Tropic.Step.of_zero Mist.kit q21 true (Mist.Rule.log_mul _ _ _ rfl q349) :); have q351 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _
                    (Tropic.spot_intro Mist.kit q26 23 q21 71 rfl rfl) q350 :); have q352 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 15)) q170 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 23))) q351 :); have q355 := (fun
                    (q353 : Tropic.Good Mist.kit true true q20) => Tropic.Step.prod_nz Mist.kit q19 (W x) q20 (@Eq.refl ℝ q20) q348 q115 (Tropic.Step.sign_zero _ _ q215 q353) :); have q356 := (Mist.Rule.bridge_lr q20 q22 false (@Iff.mp _ _
                    (@Tropic.Op.leSub _ q20 q22) hd) q355 :); have q357 := (Tropic.Lin.ofGood _ _ true q18 true _ _ q51 (Mist.Rule.bridge_lr q10 q19 false q344 q341) :); have q358 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 71 30))) (Tropic.Lin.ofGood _ _ true q18 true _ _ q47 q356) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 31))) q357 :); have q359 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                    (Nat.pow 71 28)) q213 _ q358 :); have q360 := (Tropic.Lin.plus _ _ _ _ _ q333 _ (Tropic.Lin.plus _ _ _ _ _ q352 _ q359) :); (Tropic.Lin.finish Mist.kit q26 true q18 true (Tropic.Pack.spot (Nat.pow 71 19))
                    (@Tropic.spot_intro _ _ 19 _ 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                    (Nat.pow 71 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 17)) 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 18)) 1)
                    (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 17)) 8)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 19)) (Tropic.Pack.spot
                    (Nat.pow 71 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))))) 3))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 9)) (Tropic.Pack.spot (Nat.pow 71 1)))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 11)) (Tropic.Pack.spot (Nat.pow 71 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 71 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 13)) (Tropic.Pack.spot (Nat.pow 71 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 14)))) (Tropic.Pack.swap
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 15)) (Tropic.Pack.spot (Nat.pow 71 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 14)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 21)) (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 71 23)) (Tropic.Pack.spot (Nat.pow 71 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 25))
                    (Tropic.Pack.spot (Nat.pow 71 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 26))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 18)) (Tropic.Pack.spot
                    (Nat.pow 71 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 27)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 28)) (Tropic.Pack.spot (Nat.pow 71 29))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 71 27)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 30)) (Tropic.Pack.spot (Nat.pow 71 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 24))))
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 31)) (Tropic.Pack.spot (Nat.pow 71 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 9)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 26))))
                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))) 3) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 13))))))
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 23)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 28)) (Tropic.Pack.plus (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 71 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 31))))))) q360 2 (@Tropic.checked _ q26 _ 71 rfl rfl) q229 :) :); have q379 := (Tropic.Step.prod_nz Mist.kit q3
                    (W x) q6 rfl q362 q115 :); have q380 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log (W x))) (Real.log q6)) true (Mist.Rule.log_mul _ _ _ rfl q379) :);
                    have q385 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro Mist.kit q26 11 q12 71 rfl rfl) q328 :); have q386 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 7))) q283
                    (Tropic.Pack.spot (Nat.pow 71 11)) q385 :); have q414 := (fun (q363 : ¬Tropic.Good Mist.kit true true q6) => have q381 := (Mist.Rule.bridge_l q8 q6 false (Tropic.Op.maxY Mist.kit q7 q6) q363 :);
                    have q382 := (Tropic.Lin.ofGood _ _ true q16 false _ _ q367 q381 :); have q383 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 3))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q378 q380)
                    (Tropic.Pack.spot (Nat.pow 71 5)) q382 :); have q384 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q377) _ q383 :); have q394 := (fun (q365 : ¬q173 ≤ q174) => have q387 := (Tropic.Op.orElim _ _
                    (@And.left _ _ (@And.right _ _ (@Mist.Ultra.sub K _ v _ _ qi2))) q365 :); have q388 := (@Iff.mp _ (Tropic.Good Mist.kit false false q176) (Tropic.Op.eqSub Mist.kit q3 q10) q387 :);
                    have q389 := (Mist.Rule.bridge_l q3 q10 false (Tropic.Step.of_zero _ _ false q388) q341 :); have q390 := (Tropic.Lin.ofGood _ _ true q16 false _ _ (@Tropic.spot_intro _ q26 16 _ 71 rfl rfl) q389 :);
                    have q391 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 13))) (@Tropic.Lin.ofGood _ q26 _ q16 _ _ _ q34 q331) (Tropic.Pack.spot (Nat.pow 71 16)) q390 :);
                    have q392 := (Tropic.Lin.plus _ _ _ _ _ q384 _ (Tropic.Lin.plus _ _ _ _ _ q386 _ q391) :); (Tropic.Lin.finish Mist.kit q26 true q16 true (Tropic.Pack.spot (Nat.pow 71 15))
                    (Tropic.spot_intro Mist.kit q26 15 q16 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 71 0)) (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 3)) (Tropic.Pack.spot (Nat.pow 71 4)))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 5)) (Tropic.Pack.spot (Nat.pow 71 4))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 71 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 7)) (Tropic.Pack.spot (Nat.pow 71 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 6)))))) (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 9)) (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 10)))) (Tropic.Pack.swap (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 11)) (Tropic.Pack.spot (Nat.pow 71 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 71 13)) (Tropic.Pack.spot (Nat.pow 71 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 15))
                    (Tropic.Pack.spot (Nat.pow 71 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 16)) (Tropic.Pack.spot (Nat.pow 71 9)))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 0))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 3))) (Tropic.Pack.spot (Nat.pow 71 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 71 7))) (Tropic.Pack.spot (Nat.pow 71 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 13))) (Tropic.Pack.spot (Nat.pow 71 16))))) q392 0
                    (@Tropic.checked _ q26 _ 71 rfl rfl) (Mist.Rule.bridge_s q15 q9 false q66 q168) :) :); have q395 := (@Iff.mp _ (Tropic.Good Mist.kit true true q192) (Tropic.Op.leSub Mist.kit q10 q19) (Classical.byContradiction q394) :);
                    have q399 := (fun (q364 : Tropic.Good Mist.kit false false q19) => have q396 := (Mist.Rule.bridge_nn q10 q19 true q395 (Tropic.Step.of_zero Mist.kit q19 true q364) :); have q397 := (Tropic.Step.prod_sign Mist.kit q10
                    (W x) q11 (@Eq.refl ℝ q11) true false q396 (Classical.byContradiction q74) :); (Mist.Rule.bridge_pn q15 q9 false q66 (Classical.byContradiction q77) (Mist.Rule.bridge_nn q15 q11 true q323 q397) :) :);
                    have q401 := (Tropic.Step.prod_nz Mist.kit q19 (W x) q20 rfl q399 q115 :); have q402 := (Tropic.Step.of_zero Mist.kit q21 true (Mist.Rule.log_mul _ _ _ rfl q401) :); have q403 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _
                    (Tropic.spot_intro Mist.kit q26 23 q21 71 rfl rfl) q402 :); have q404 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 15)) q170 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 23))) q403 :);
                    have q406 := (Tropic.Lin.ofGood _ _ true q18 true _ _ q51 (Mist.Rule.bridge_lr q10 q19 false q395 q341) :); have q411 := (fun (q400 : ¬Tropic.Good Mist.kit true true q20) =>
                    have q405 := (Mist.Rule.bridge_lr q20 q22 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q20 q22) hd) q400 :); have q407 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 30)))
                    (Tropic.Lin.ofGood _ _ true q18 true _ _ q47 q405) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 31))) q406 :); have q408 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 28)) q213 _ q407 :);
                    have q409 := (Tropic.Lin.plus _ _ _ _ _ q333 _ (Tropic.Lin.plus _ _ _ _ _ q404 _ q408) :); (Tropic.Lin.finish Mist.kit q26 true q18 true (Tropic.Pack.spot (Nat.pow 71 19))
                    (Tropic.spot_intro Mist.kit q26 19 q18 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                    (Nat.pow 71 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 17)) 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 18)) 1)
                    (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 17)) 8)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 19)) (Tropic.Pack.spot
                    (Nat.pow 71 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))))) 3))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 9)) (Tropic.Pack.spot (Nat.pow 71 1)))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 11)) (Tropic.Pack.spot (Nat.pow 71 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 71 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 13)) (Tropic.Pack.spot (Nat.pow 71 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 14)))) (Tropic.Pack.swap
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 15)) (Tropic.Pack.spot (Nat.pow 71 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 14)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 21)) (Tropic.Pack.spot (Nat.pow 71 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 71 23)) (Tropic.Pack.spot (Nat.pow 71 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 25))
                    (Tropic.Pack.spot (Nat.pow 71 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 26))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 18)) (Tropic.Pack.spot
                    (Nat.pow 71 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 27)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 28)) (Tropic.Pack.spot (Nat.pow 71 29))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 71 27)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 30)) (Tropic.Pack.spot (Nat.pow 71 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 24))))
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 31)) (Tropic.Pack.spot (Nat.pow 71 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 9)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 26))))
                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))) 3) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 13))))))
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 23)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 28)) (Tropic.Pack.plus (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 71 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 31))))))) q409 2 (@Tropic.checked _ q26 _ 71 rfl rfl) q229 :) :); have q412 := (Tropic.Step.sign_zero _ _ q215
                    (Classical.byContradiction q411) :); (Tropic.Step.prod_nz Mist.kit q19 (W x) q20 (@Eq.refl ℝ q20) q399 q115 q412 :) :); have q415 := (Tropic.Step.sign_zero _ _ q75 (Classical.byContradiction q414) :);
                    (Tropic.Step.prod_nz Mist.kit q3 (W x) q6 (@Eq.refl ℝ q6) q362 q115 q415 :)
                  exact Classical.byContradiction q417)⟩
  refine ⟨?_, ?_⟩
  · intro x L hL h0 h1
    obtain ⟨j, hj⟩ := good x L hL
    rw [h0, h1] at hj
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q3 := Tropic.Op.mul Mist.kit (DFunLike.coe v 0) (W x)
     let q4 := Tropic.Op.sup Mist.kit q3 q3
     have q5 := Tropic.Op.ltNot Mist.kit (Tropic.Op.pow Mist.kit r 4) q4
     have q7 := fun (q2 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 (Tropic.Op.pow Mist.kit r 4))) => Iff.mp q5 hj (@Iff.mpr _ _ (@Tropic.Op.leSub _ q4 _) q2)
     have q8 := Tropic.Step.pow_even Mist.kit r (Tropic.Op.pow Mist.kit r 4) 2 rfl
     have q10 := fun (q9 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q4 q3)) => q9 (Tropic.Op.maxComp _ _ _ q9)
     have q11 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q10)
     have q15 := fun (q12 : ¬Tropic.Good Mist.kit true false (W x)) => have q13 := (Tropic.Step.prod_sign Mist.kit (DFunLike.coe v 0) (W x) q3 rfl false true (@And.left _ _ (@Mist.Abs.basic K _ v _)) (Tropic.Step.sign_cover _ _ q12) :);
       (Mist.Rule.bridge_pn q4 (Tropic.Op.pow Mist.kit r 4) false q7 q8 (Mist.Rule.bridge_nn q4 q3 true q11 q13) :)
     have q16 := Mist.Rule.eq_sign _ (Tropic.Step.zero Mist.kit) true (@Mist.Abs.zero K qi1 v)
     have q17 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q18 := @Iff.mpr (Tropic.Good Mist.kit true true (DFunLike.coe v 0)) (Tropic.Good Mist.kit true true (Tropic.Step.zero Mist.kit)) q16 q17
     have q19 := Tropic.Step.prod_sign _ _ _ q3 (@Eq.refl ℝ q3) _ _ q18 (Classical.byContradiction q15)
     have q20 := Mist.Rule.bridge_pn q4 (Tropic.Op.pow Mist.kit r 4) false q7 q8 (Mist.Rule.bridge_nn q4 q3 true q11 q19)
     exact Classical.byContradiction (fun (q1 : ¬False) => q20))
  · intro x y hxy hsmall
    obtain ⟨L, hL, t, c, step⟩ := cov.cover x y hxy (by (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 := Tropic.Step.one Mist.kit
                                                         have q3 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log r)
                                                         let q4 := Tropic.Op.pow Mist.kit r 2
                                                         let q5 := Real.log (d x y)
                                                         let q6 := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log r)
                                                         let q7 := Tropic.Op.pow Mist.kit r 8
                                                         let q8 : (Tropic.Basis Mist.kit) := { base := 51, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log r)
                                                                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) q5) fun h => q5)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4
                                                           (fun h => q6) fun h => Real.log q2) (Tropic.fork Mist.kit 6 (fun h => Real.log q7) fun h => Tropic.Op.sub Mist.kit q5 (Real.log q7))) }
                                                         have q9 := Tropic.spot_intro Mist.kit q8 1 (Real.log r) 51 rfl rfl
                                                         have q10 := Tropic.spot_intro Mist.kit q8 5 (Real.log q2) 51 rfl rfl
                                                         have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q8 4 q6 51 rfl rfl) _ _ q9 _ _ q10 q3
                                                         have q12 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) 6
                                                         have q13 := Tropic.spot_intro Mist.kit q8 6 (Real.log q7) 51 rfl rfl
                                                         have q14 := Tropic.Lin.rscale _ _ _ _ q13 _ _ q9 _ _ (Mist.Rule.log_pow r 8)
                                                         have q15 := Tropic.spot_intro Mist.kit q8 7 (Tropic.Op.sub Mist.kit q5 (Real.log q7)) 51 rfl rfl
                                                         have q16 := Tropic.Lin.radd _ _ _ _ q15 _ _ q13 _ _ (Tropic.spot_intro Mist.kit q8 3 q5 51 rfl rfl) (Tropic.Op.subRow Mist.kit q5 (Real.log q7))
                                                         have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q16
                                                         have q18 := Tropic.spot_intro Mist.kit q8 0 (Real.log q4) 51 rfl rfl
                                                         have q19 := Tropic.Lin.rscale _ _ _ _ q18 _ _ q9 _ _ (Mist.Rule.log_pow r 2)
                                                         have q20 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q8 2 _ 51 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q8 3 q5 51 rfl rfl) _ _ q18 (Tropic.Op.subRow Mist.kit (Real.log q4) q5)
                                                         have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20) _ (Tropic.Lin.rzPlus _ _ _ q12 _ q17)
                                                         have q27 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (d x y)
                                                         have q29 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (d x y) q7)) (Tropic.Op.leSub Mist.kit (d x y) q7) hsmall
                                                         have q32 := fun (q26 : Tropic.Good Mist.kit true true q4) => have q28 := (@Iff.mpr (Tropic.Good Mist.kit false false q7) (Tropic.Good Mist.kit false false r)
                                                           (Tropic.Step.pow_zero_link Mist.kit r q7 7 rfl) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link _ r q4 1 rfl) (@Tropic.Step.sign_zero _ q4 (@Tropic.Step.pow_even _ r q4 1 rfl) q26)) :);
                                                           have q30 := (Mist.Rule.bridge_nn (d x y) q7 true q29 (Tropic.Step.of_zero _ _ true q28) :); (@Iff.mp (0 < d x y) (¬Tropic.Good Mist.kit true true (d x y)) q27 hxy q30 :)
                                                         have q33 := Tropic.spot_intro Mist.kit q8 2 (Tropic.Op.sub Mist.kit (Real.log q4) q5) 51 rfl rfl
                                                         have q36 := Tropic.Step.of_zero Mist.kit (Real.log q2) true Real.log_one
                                                         have q37 := Tropic.Lin.times Mist.kit q8 true q6 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q10 q36) 6
                                                         have q38 := @Iff.mp (0 < d x y) (¬Tropic.Good Mist.kit true true (d x y)) q27 hxy
                                                         have q39 := Tropic.Lin.ofGood _ _ true q6 true _ _ q15 (Mist.Rule.bridge_lr (d x y) q7 false q29 q38)
                                                         have q40 := Tropic.Lin.plus _ _ _ _ _ q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))) q39
                                                         have q44 := fun (q41 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 r)) => have q42 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 r))
                                                           (Tropic.Op.leSub Mist.kit q2 r) q41 :); (@Iff.mp (r < 1) _ (Tropic.Op.ltNot Mist.kit r q2) hs q42 :)
                                                         have q45 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) r
                                                         have q46 := @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q45 hr
                                                         have q48 := fun (q1 : ¬d x y < r ^ 2) => have q24 := (fun (q22 : ¬Tropic.Op.le Mist.kit q4 (d x y)) => have q23 := (Iff.mpr (Tropic.Op.ltNot Mist.kit (d x y) q4) q22 :);
                                                           (q1 q23 :) :); have q25 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 (d x y))) (Tropic.Op.leSub Mist.kit q4 (d x y)) (Classical.byContradiction q24) :);
                                                           have q34 := (Tropic.Lin.ofGood _ _ true q6 true _ _ q33 (Mist.Rule.bridge_lr q4 (d x y) false q25 q32) :); have q35 := (Tropic.Lin.plus _ _ _ _ _
                                                           (Tropic.Lin.ofZero _ _ true q6 _ q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2))) q34 :);
                                                           (Tropic.Lin.finish Mist.kit q8 true q6 true (Tropic.Pack.spot (Nat.pow 51 4)) (@Tropic.spot_intro _ _ 4 _ 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 1)) 2)))
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 2)) (Tropic.Pack.spot (Nat.pow 51 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 0))))) (Tropic.Pack.plus
                                                              (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 4)) (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 51 5))))) 6) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                              (Tropic.Pack.spot (Nat.pow 51 1)) 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 7)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 51 3))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 51 5))) 6) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q40) 5 (@Tropic.checked _ q8 _ 51 rfl rfl)
                                                              (Mist.Rule.bridge_s q2 r false q44 q46) :)
                                                         exact Classical.byContradiction q48))
    obtain ⟨j, hj⟩ := good x L hL
    refine ⟨j, ?_⟩
    have he := step.error _ (fm j) (fb j)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 := DFunLike.coe v (f j x)
     let q3 := DFunLike.coe v (f j y)
     let q4 : ℝ := Tropic.Op.pow Mist.kit r 8
     let q5 : ℝ := Tropic.Op.mul Mist.kit q4 (d x y)
     let q6 : ℝ := Tropic.Op.mul Mist.kit q3 (W y)
     let q7 : ℝ := Tropic.Op.mul Mist.kit q2 (W x)
     let q8 : ℝ := Tropic.Op.sup Mist.kit q7 q6
     let q9 : ℝ := Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q8)
     let q10 : ℝ := Tropic.Op.mul Mist.kit (d x y) r
     let q11 := DFunLike.coe v t
     let q12 := DFunLike.coe v c
     let q13 : ℝ := Tropic.Op.mul Mist.kit q12 (W x)
     let q14 : ℝ := Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log r)
     let q15 : ℝ := Tropic.Op.pow Mist.kit r 4
     let q16 := DFunLike.coe v (DFunLike.coe L (f j))
     let q17 : ℝ := Tropic.Op.mul Mist.kit q16 (W x)
     let q18 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16) (Real.log (W x))) (Real.log q17)
     let q19 : ℝ := Tropic.Op.sup Mist.kit q7 q17
     let q20 := DFunLike.coe v (c * f j y - f j x)
     let q21 := Real.log q20
     let q22 := DFunLike.coe v (t * DFunLike.coe L (f j))
     let q23 := DFunLike.coe v (c * f j y)
     let q24 : ℝ := Tropic.Op.mul Mist.kit q11 q16
     let q25 : ℝ := Tropic.Op.mul Mist.kit q12 q3
     let q26 : ℝ := Tropic.Op.mul Mist.kit q11 r
     let q27 := DFunLike.coe v (c * f j y - f j x - t * DFunLike.coe L (f j))
     let q28 : ℝ := Tropic.Op.mul Mist.kit q27 (W x)
     let q29 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q27) (Real.log (W x))) (Real.log q28)
     let q30 : ℝ := Tropic.Op.div Mist.kit q11 r
     let q31 : ℝ := Tropic.Op.pow Mist.kit q30 2
     let q32 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (W x))) (Real.log q7)
     let q33 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) q21
     let q34 : (Tropic.Basis Mist.kit) := { base := 113, env := Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h =>
                                              Real.log r) (Tropic.fork Mist.kit 2 (fun h => Real.log (d x y)) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log (d x y)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                              Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log (d x y))) (Real.log q5)) fun h => Real.log q5) (Tropic.fork Mist.kit 6 (fun h => Real.log q3) fun h => Real.log (W y))))
                                              (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log (W y))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                              (Real.log q3) (Real.log (W y))) (Real.log q6)) (Tropic.fork Mist.kit 10 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q6))) (Tropic.fork Mist.kit 13
                                              (Tropic.fork Mist.kit 12 (fun h => Real.log q8) fun h => q9) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.add Mist.kit (Real.log (d x y)) (Real.log r)) (Tropic.fork Mist.kit 15 (fun h =>
                                              Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (d x y)) (Real.log r)) (Real.log q10)) fun h => Real.log q10))))) (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 20
                                              (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 19 (fun h => Real.log q12) fun h =>
                                              Real.log (W x))) (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 21 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log (W x))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                              (Real.log q12) (Real.log (W x))) (Real.log q13)) (Tropic.fork Mist.kit 23 (fun h => Real.log q13) fun h => q14))) (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25
                                              (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Real.log q15) (Tropic.fork Mist.kit 27 (fun h => Real.log q16) fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log (W x))))
                                              (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 29 (fun h => q18) fun h => Real.log q17) (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.sub Mist.kit (Real.log q19) (Real.log q17))
                                              (Tropic.fork Mist.kit 32 (fun h => Real.log q19) fun h => Tropic.Op.sub Mist.kit (Real.log q19) (Real.log q15))))))) (Tropic.fork Mist.kit 50 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 37
       (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit q21 (Real.log q22)) fun h => Real.log q22) (Tropic.fork Mist.kit 36 (fun h => q21) fun h => Tropic.Op.sub Mist.kit q21 (Real.log q23)))
       (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 38 (fun h => Real.log q23) fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q16)) (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11)
       (Real.log q16)) (Real.log q24)) fun h => Real.log q24))) (Tropic.fork Mist.kit 45 (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 42 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q3)) (Real.log q25)) (Tropic.fork Mist.kit 44 (fun h => Real.log q25) fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log r))) (Tropic.fork Mist.kit 47 (Tropic.fork Mist.kit 46
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log r)) (Real.log q26)) fun h => Real.log q26) (Tropic.fork Mist.kit 48 (fun h => Tropic.Op.sub Mist.kit (Real.log q26) (Real.log (d x y)))
       (Tropic.fork Mist.kit 49 (fun h => Tropic.Op.sub Mist.kit (Real.log (d x y)) (Real.log q4)) fun h => Real.log q27))))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 54 (Tropic.fork Mist.kit 52 (Tropic.fork Mist.kit 51 (fun h =>
       Tropic.Op.add Mist.kit (Real.log q27) (Real.log (W x))) fun h => q29) (Tropic.fork Mist.kit 53 (fun h => Real.log q28) fun h => Real.log (Tropic.Op.inv Mist.kit r))) (Tropic.fork Mist.kit 56 (Tropic.fork Mist.kit 55 (fun h =>
       Tropic.Step.zero Mist.kit) fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log (Tropic.Op.inv Mist.kit r))) (Tropic.fork Mist.kit 57 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log
       (Tropic.Op.inv Mist.kit r))) (Real.log q30)) (Tropic.fork Mist.kit 58 (fun h => Real.log q30) fun h => Real.log q31)))) (Tropic.fork Mist.kit 63 (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 60 (fun h => Tropic.Op.sub Mist.kit
       (Real.log q28) (Real.log q31)) fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q27)) (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q7)) fun h => Real.log q7)) (Tropic.fork Mist.kit 65
       (Tropic.fork Mist.kit 64 (fun h => Tropic.Op.sub Mist.kit (Real.log q19) (Real.log q7)) fun h => Real.log q2) (Tropic.fork Mist.kit 66 (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log (W x))) (Tropic.fork Mist.kit 67
       (fun h => q32) fun h => q33)))))) }
     have q35 := Tropic.spot_intro Mist.kit q34 0 (Real.log q4) 113 rfl rfl
     have q36 := Tropic.spot_intro Mist.kit q34 2 (Real.log (d x y)) 113 rfl rfl
     have q37 := Tropic.spot_intro Mist.kit q34 3 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log (d x y))) 113 rfl rfl
     have q38 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q4) (Real.log (d x y)))
     have q39 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q34 _ _ (@Tropic.spot_intro _ q34 4 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 5 _ 113 rfl rfl) _ _ q37 (@Tropic.Op.subRow _ _ _))
     have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q35 _ _ q36 _ _ q37 q38) _ q39
     have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 113 rfl rfl) 1 8 (@Mist.Rule.log_pow r 8))) _ q40
     have q42 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q34 9 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 10 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 8 _ 113 rfl rfl) (@Tropic.Op.subRow _ _ _)
     have q43 := Tropic.spot_intro Mist.kit q34 11 (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q6)) 113 rfl rfl
     have q44 := Tropic.spot_intro Mist.kit q34 10 (Real.log q6) 113 rfl rfl
     have q45 := Tropic.spot_intro Mist.kit q34 12 (Real.log q8) 113 rfl rfl
     have q46 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log q6)
     have q47 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q43 _ _ q44 _ _ q45 q46)
     have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q34 _ (@Tropic.Lin.radd _ q34 _ _ (@Tropic.spot_intro _ q34 6 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 7 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 8 _ 113 rfl rfl) rfl)) _
       (Tropic.Lin.rzPlus _ _ _ q42 _ q47)
     have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q34 _ (@Tropic.Lin.radd _ q34 _ _ q36 _ _ (@Tropic.spot_intro _ q34 1 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 14 _ 113 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q34 _ _
       (@Tropic.spot_intro _ q34 15 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 16 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 14 _ 113 rfl rfl) (@Tropic.Op.subRow _ _ _))
     have q50 := Tropic.spot_intro Mist.kit q34 5 (Real.log q5) 113 rfl rfl
     have q51 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log q8)
     have q52 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q34 13 q9 113 rfl rfl) _ _ q45 _ _ q50 q51
     have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q52) _ q49
     have q54 := Tropic.spot_intro Mist.kit q34 18 (Real.log q11) 113 rfl rfl
     have q55 := Tropic.spot_intro Mist.kit q34 16 (Real.log q10) 113 rfl rfl
     have q56 := Tropic.Op.subRow Mist.kit (Real.log q10) (Real.log q11)
     have q57 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q34 17 _ 113 rfl rfl) _ _ q54 _ _ q55 q56
     have q58 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q34 _ _ (@Tropic.spot_intro _ q34 19 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 20 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 21 _ 113 rfl rfl) rfl)
     have q59 := Tropic.spot_intro Mist.kit q34 23 (Real.log q13) 113 rfl rfl
     have q60 := Tropic.spot_intro Mist.kit q34 7 (Real.log (W y)) 113 rfl rfl
     have q61 := Tropic.Lin.req _ _ _ _ q59 _ _ q60 (Mist.Rule.eq_log _ _ (Step.weight step))
     have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q34 _ _ (@Tropic.spot_intro _ q34 22 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 23 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 21 _ 113 rfl rfl) (@Tropic.Op.subRow _ _ _)) _
       (Tropic.Lin.rzNeg _ _ _ q61)
     have q63 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q57 _ q58) _ q62
     have q64 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q41 _ q48) _ (Tropic.Lin.rzPlus _ _ _ q53 _ q63)
     have q65 := Tropic.spot_intro Mist.kit q34 24 q14 113 rfl rfl
     have q66 := Tropic.spot_intro Mist.kit q34 1 (Real.log r) 113 rfl rfl
     have q67 := Tropic.spot_intro Mist.kit q34 25 (Real.log (Tropic.Step.one Mist.kit)) 113 rfl rfl
     have q68 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log r)
     have q69 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q65 _ _ q66 _ _ q67 q68)
     have q70 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q69 3) _ (@Tropic.Lin.rzPlus _ q34 _ (@Tropic.Lin.rscale _ q34 _ _ (@Tropic.spot_intro _ q34 26 _ 113 rfl rfl) _ _ q66 1 4 (@Mist.Rule.log_pow r 4)) _
       (@Tropic.Lin.radd _ q34 _ _ (@Tropic.spot_intro _ q34 27 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 20 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 28 _ 113 rfl rfl) rfl))
     have q71 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q34 q18 _ (@Tropic.spot_intro _ q34 29 q18 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 30 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 28 _ 113 rfl rfl) (@Tropic.Op.subRow _ _ _))
     have q72 := Tropic.spot_intro Mist.kit q34 31 (Tropic.Op.sub Mist.kit (Real.log q19) (Real.log q17)) 113 rfl rfl
     have q73 := Tropic.spot_intro Mist.kit q34 30 (Real.log q17) 113 rfl rfl
     have q74 := Tropic.spot_intro Mist.kit q34 32 (Real.log q19) 113 rfl rfl
     have q75 := Tropic.Op.subRow Mist.kit (Real.log q19) (Real.log q17)
     have q76 := Tropic.Lin.rzPlus _ _ _ q71 _ (Tropic.Lin.radd _ _ _ _ q72 _ _ q73 _ _ q74 q75)
     have q77 := Tropic.spot_intro Mist.kit q34 26 (Real.log q15) 113 rfl rfl
     have q78 := Tropic.spot_intro Mist.kit q34 33 (Tropic.Op.sub Mist.kit (Real.log q19) (Real.log q15)) 113 rfl rfl
     have q79 := Tropic.Op.subRow Mist.kit (Real.log q19) (Real.log q15)
     have q80 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q78 _ _ q77 _ _ q74 q79)
     have q81 := Tropic.spot_intro Mist.kit q34 36 q21 113 rfl rfl
     have q82 := Tropic.spot_intro Mist.kit q34 34 (Tropic.Op.sub Mist.kit q21 (Real.log q22)) 113 rfl rfl
     have q83 := Tropic.spot_intro Mist.kit q34 35 (Real.log q22) 113 rfl rfl
     have q84 := Tropic.Lin.radd _ _ _ _ q82 _ _ q83 _ _ q81 (Tropic.Op.subRow Mist.kit q21 (Real.log q22))
     have q85 := Tropic.Lin.rzPlus _ _ _ q80 _ (Tropic.Lin.rzNeg _ _ _ q84)
     have q86 := Tropic.Lin.rzPlus _ _ _ q70 _ (Tropic.Lin.rzPlus _ _ _ q76 _ q85)
     have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q34 _ (@Tropic.Lin.radd _ q34 _ _ q54 _ _ (@Tropic.spot_intro _ q34 27 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 39 _ 113 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q34 _ _
       (@Tropic.spot_intro _ q34 40 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 41 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 39 _ 113 rfl rfl) (@Tropic.Op.subRow _ _ _))
     have q88 := Tropic.spot_intro Mist.kit q34 38 (Real.log q23) 113 rfl rfl
     have q89 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q34 37 _ 113 rfl rfl) _ _ q88 _ _ q81 (Tropic.Op.subRow Mist.kit q21 (Real.log q23))
     have q90 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q34 _ _ q83 _ _ (@Tropic.spot_intro _ q34 41 _ 113 rfl rfl) (@Mist.Rule.eq_log q22 q24 (@Mist.Abs.mul K _ v t _))) _ (@Tropic.Lin.radd _ q34 _ _
       (@Tropic.spot_intro _ q34 19 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 6 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 42 _ 113 rfl rfl) rfl)
     have q91 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q34 _ _ q88 _ _ (@Tropic.spot_intro _ q34 44 _ 113 rfl rfl) (@Mist.Rule.eq_log q23 q25 (@Mist.Abs.mul K _ v c _)))
     have q92 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q34 _ (@Tropic.Lin.radd _ q34 _ _ (@Tropic.spot_intro _ q34 43 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 44 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 42 _ 113 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q91
     have q93 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q89 _ q87) _ (Tropic.Lin.rzPlus _ _ _ q90 _ q92)
     have q94 := Tropic.Lin.rzPlus _ _ _ q64 _ (Tropic.Lin.rzPlus _ _ _ q86 _ q93)
     have q96 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (d x y)
     have q97 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (d x y) q4)) (Tropic.Op.leSub Mist.kit (d x y) q4) hsmall
     have q100 := fun (q95 : Tropic.Good Mist.kit false false q4) => have q98 := (Mist.Rule.bridge_nn (d x y) q4 true q97 (Tropic.Step.of_zero Mist.kit q4 true q95) :);
       (@Iff.mp (0 < d x y) (¬Tropic.Good Mist.kit true true (d x y)) q96 hxy q98 :)
     have q103 := fun (q101 : Tropic.Good Mist.kit false false (d x y)) => @Iff.mp (0 < d x y) (¬Tropic.Good Mist.kit true true (d x y)) q96 hxy (Tropic.Step.of_zero Mist.kit (d x y) true q101)
     have q104 := Tropic.Step.prod_nz Mist.kit q4 (d x y) q5 (@Eq.refl ℝ q5) q100 q103
     have q105 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log (d x y))) (Real.log q5)) false (Mist.Rule.log_mul _ _ _ rfl q104)
     have q106 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro _ q34 4 _ 113 rfl rfl) q105
     have q107 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q94) (Tropic.Pack.spot (Nat.pow 113 4)) q106
     have q109 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q34 _ (@Tropic.Lin.rscale _ q34 _ _ q35 _ _ q66 1 8 (@Mist.Rule.log_pow r 8))) _ (Tropic.Lin.radd _ _ _ _ q35 _ _ q36 _ _ q37 q38)
     have q110 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q34 _ (@Tropic.Lin.radd _ q34 _ _ (@Tropic.spot_intro _ q34 65 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 20 _ 113 rfl rfl) _ _
       (@Tropic.spot_intro _ q34 66 _ 113 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q34 q32 _ (@Tropic.spot_intro _ q34 67 q32 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 63 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 66 _ 113 rfl rfl)
       (@Tropic.Op.subRow _ _ _))
     have q111 := Tropic.Lin.rzPlus _ _ _ q109 _ (Tropic.Lin.rzPlus _ _ _ q39 _ q110)
     have q112 := Tropic.spot_intro Mist.kit q34 62 (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q7)) 113 rfl rfl
     have q113 := Tropic.spot_intro Mist.kit q34 63 (Real.log q7) 113 rfl rfl
     have q114 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log q7)
     have q115 := Tropic.Lin.radd _ _ _ _ q112 _ _ q113 _ _ q45 q114
     have q116 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q115) _ (Tropic.Lin.rzNeg _ _ _ q52)
     have q117 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q34 _ (@Tropic.Lin.radd _ q34 _ _ q36 _ _ q66 _ _ (@Tropic.spot_intro _ q34 14 _ 113 rfl rfl) rfl)) _ (@Tropic.Lin.rzPlus _ q34 _ (@Tropic.Lin.radd _ q34 _ _
       (@Tropic.spot_intro _ q34 15 _ 113 rfl rfl) _ _ q55 _ _ (@Tropic.spot_intro _ q34 14 _ 113 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ q57)
     have q118 := Tropic.Lin.rzPlus _ _ _ q111 _ (Tropic.Lin.rzPlus _ _ _ q116 _ q117)
     have q119 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q34 _ (Tropic.Lin.rzTimes _ _ _ q69 3) _ (@Tropic.Lin.rscale _ q34 _ _ q77 _ _ q66 1 4 (@Mist.Rule.log_pow r 4))) _ (@Tropic.Lin.rzPlus _ q34 _ (@Tropic.Lin.radd _ q34 _ _
       (@Tropic.spot_intro _ q34 27 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 20 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 28 _ 113 rfl rfl) rfl) _ q76)
     have q120 := Tropic.spot_intro Mist.kit q34 68 q33 113 rfl rfl
     have q121 := Tropic.spot_intro Mist.kit q34 65 (Real.log q2) 113 rfl rfl
     have q122 := Tropic.Lin.radd _ _ _ _ q120 _ _ q81 _ _ q121 (Tropic.Op.subRow Mist.kit (Real.log q2) q21)
     have q123 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q84) _ (Tropic.Lin.rzNeg _ _ _ q122)
     have q124 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q34 _ _ (@Tropic.spot_intro _ q34 40 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 41 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 39 _ 113 rfl rfl) (@Tropic.Op.subRow _ _ _)) _
       (@Tropic.Lin.req _ q34 _ _ q83 _ _ (@Tropic.spot_intro _ q34 41 _ 113 rfl rfl) (@Mist.Rule.eq_log q22 q24 (@Mist.Abs.mul K _ v t _)))
     have q125 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q34 _ (@Tropic.Lin.radd _ q34 _ _ q54 _ _ (@Tropic.spot_intro _ q34 27 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 39 _ 113 rfl rfl) rfl)) _ q124
     have q126 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q80 _ q123) _ q125
     have q127 := Tropic.Lin.rzPlus _ _ _ q118 _ (Tropic.Lin.rzPlus _ _ _ q119 _ q126)
     have q128 := Tropic.spot_intro Mist.kit q34 67 q32 113 rfl rfl
     have q130 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q34 _ (@Tropic.Lin.rscale _ q34 _ _ q35 _ _ q66 1 8 (@Mist.Rule.log_pow r 8))) _ (@Tropic.Lin.rzNeg _ q34 _ (@Tropic.Lin.radd _ q34 _ _ q54 _ _ q66 _ _
       (@Tropic.spot_intro _ q34 45 _ 113 rfl rfl) rfl))
     have q131 := Tropic.spot_intro Mist.kit q34 47 (Real.log q26) 113 rfl rfl
     have q132 := Tropic.spot_intro Mist.kit q34 45 (Tropic.Op.add Mist.kit (Real.log q11) (Real.log r)) 113 rfl rfl
     have q133 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log r)) (Real.log q26)
     have q134 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q34 46 _ 113 rfl rfl) _ _ q131 _ _ q132 q133
     have q135 := Tropic.Op.subRow Mist.kit (Real.log q26) (Real.log (d x y))
     have q136 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q34 48 _ 113 rfl rfl) _ _ q36 _ _ q131 q135
     have q137 := Tropic.Lin.rzPlus _ _ _ q134 _ (Tropic.Lin.rzPlus _ _ _ q136 _ q69)
     have q138 := Tropic.Op.subRow Mist.kit (Real.log (d x y)) (Real.log q4)
     have q139 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q34 49 _ 113 rfl rfl) _ _ q35 _ _ q36 q138
     have q140 := Tropic.Lin.rscale _ _ _ _ q77 _ _ q66 _ _ (Mist.Rule.log_pow r 4)
     have q141 := Tropic.Lin.rzPlus _ _ _ q140 _ (@Tropic.Lin.radd _ q34 _ _ (@Tropic.spot_intro _ q34 27 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 20 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 28 _ 113 rfl rfl) rfl)
     have q142 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q139 _ q141) _ (@Tropic.Lin.rzPlus _ q34 _ q71 _ (@Tropic.Lin.rzPlus _ q34 _ (Tropic.Lin.radd _ _ _ _ q72 _ _ q73 _ _ q74 q75) _ q80))
     have q143 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q130 _ q137) _ q142
     have q144 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q34 _ (@Tropic.Lin.radd _ q34 _ _ (@Tropic.spot_intro _ q34 50 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 20 _ 113 rfl rfl) _ _
       (@Tropic.spot_intro _ q34 51 _ 113 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q34 q29 _ (@Tropic.spot_intro _ q34 52 q29 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 53 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 51 _ 113 rfl rfl)
       (@Tropic.Op.subRow _ _ _))
     have q145 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q34 _ (@Tropic.Lin.radd _ q34 _ _ (@Tropic.spot_intro _ q34 54 _ 113 rfl rfl) _ _ q66 _ _ (@Tropic.spot_intro _ q34 55 _ 113 rfl rfl) (@Mist.Rule.log_inv r))) 2
     have q146 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q34 _ (@Tropic.Lin.radd _ q34 _ _ (@Tropic.spot_intro _ q34 57 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 58 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 56 _ 113 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) 2
     have q147 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q34 _ (@Tropic.Lin.radd _ q34 _ _ q54 _ _ (@Tropic.spot_intro _ q34 54 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 56 _ 113 rfl rfl) rfl) 2) _ q146
     have q148 := Tropic.Lin.rzPlus _ _ _ q144 _ (Tropic.Lin.rzPlus _ _ _ q145 _ q147)
     have q149 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ q34 _ _ (@Tropic.spot_intro _ q34 59 _ 113 rfl rfl) _ _ (@Tropic.spot_intro _ q34 58 _ 113 rfl rfl) 1 2 (@Mist.Rule.log_pow q30 2))
     have q150 := Tropic.spot_intro Mist.kit q34 60 (Tropic.Op.sub Mist.kit (Real.log q28) (Real.log q31)) 113 rfl rfl
     have q151 := Tropic.spot_intro Mist.kit q34 59 (Real.log q31) 113 rfl rfl
     have q152 := Tropic.spot_intro Mist.kit q34 53 (Real.log q28) 113 rfl rfl
     have q153 := Tropic.Op.subRow Mist.kit (Real.log q28) (Real.log q31)
     have q154 := Tropic.Lin.radd _ _ _ _ q150 _ _ q151 _ _ q152 q153
     have q155 := Tropic.spot_intro Mist.kit q34 61 (Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q27)) 113 rfl rfl
     have q156 := Tropic.spot_intro Mist.kit q34 50 (Real.log q27) 113 rfl rfl
     have q157 := Tropic.Op.subRow Mist.kit (Real.log q22) (Real.log q27)
     have q158 := Tropic.Lin.radd _ _ _ _ q155 _ _ q156 _ _ q83 q157
     have q159 := Tropic.Lin.rzPlus _ _ _ q149 _ (Tropic.Lin.rzPlus _ _ _ q154 _ q158)
     have q160 := Tropic.Lin.rzPlus _ _ _ q148 _ (Tropic.Lin.rzPlus _ _ _ q159 _ q125)
     have q161 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q143 _ q160)
     have q162 := Tropic.spot_intro Mist.kit q34 55 (Tropic.Step.zero Mist.kit) 113 rfl rfl
     have q163 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q164 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 55))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q162 q163) 2
     have q170 := fun (q166 : Tropic.Good Mist.kit false false r) => have q167 := (@Iff.mpr (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false r) (Tropic.Step.pow_zero_link Mist.kit r q4 7 rfl) q166 :);
       have q168 := (Mist.Rule.bridge_nn (d x y) q4 true q97 (Tropic.Step.of_zero Mist.kit q4 true q167) :); (@Iff.mp (0 < d x y) (¬Tropic.Good Mist.kit true true (d x y)) q96 hxy q168 :)
     have q173 := fun (q171 : ¬Tropic.Good Mist.kit true false (d x y)) => @Iff.mp (0 < d x y) (¬Tropic.Good Mist.kit true true (d x y)) q96 hxy (Tropic.Step.sign_cover _ _ q171)
     have q174 := Tropic.Step.inv_good Mist.kit r (Tropic.Op.inv Mist.kit r) rfl true false
     have q176 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) r
     have q177 := Tropic.Step.inv_good Mist.kit r (Tropic.Op.inv Mist.kit r) rfl true true
     have q179 := fun (q175 : ¬Tropic.Good Mist.kit true false (Tropic.Op.inv Mist.kit r)) => @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q176 hr (Iff.mp q177 (Tropic.Step.sign_cover _ _ q175))
     have q180 := Tropic.Step.prod_sign _ _ _ q10 rfl _ _ (Classical.byContradiction q173) (Iff.mp q174 (Classical.byContradiction q179))
     have q181 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q11)) (Tropic.Op.leSub Mist.kit q10 q11) (Step.upper step)
     have q184 := fun (q165 : Tropic.Good Mist.kit false false q11) => have q182 := (Mist.Rule.bridge_nn q10 q11 true q181 (Tropic.Step.of_zero Mist.kit q11 true q165) :);
       (Tropic.Step.prod_nz Mist.kit (d x y) r q10 rfl q103 q170 (Tropic.Step.sign_zero _ _ q180 q182) :)
     have q185 := Tropic.Step.prod_nz Mist.kit q11 r q26 rfl q184 q170
     have q186 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log r)) (Real.log q26)) true (Mist.Rule.log_mul _ _ _ rfl q185)
     have q187 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro _ q34 46 _ 113 rfl rfl) q186
     have q188 := Tropic.Lin.plus _ _ _ _ _ q164 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 46))) q187
     have q190 := Tropic.Step.prod_sign Mist.kit q11 r q26 (@Eq.refl ℝ q26) false false (And.left (@Mist.Abs.basic K qi1 v t)) (Iff.mp q174 (Classical.byContradiction q179))
     have q192 := fun (q189 : Tropic.Good Mist.kit true true q26) => Tropic.Step.prod_nz Mist.kit q11 r q26 rfl q184 q170 (Tropic.Step.sign_zero _ _ q190 q189)
     have q193 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q26 (d x y))) (Tropic.Op.leSub Mist.kit q26 (d x y)) (Step.lower step)
     have q194 := Tropic.Lin.ofGood _ _ true q14 true _ _ (@Tropic.spot_intro _ q34 48 _ 113 rfl rfl) (Mist.Rule.bridge_lr q26 (d x y) false q193 q192)
     have q195 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one
     have q196 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 48))) q194 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q67 q195)
     have q197 := Tropic.spot_intro Mist.kit q34 29 q18 113 rfl rfl
     let q200 : ℝ := Tropic.Op.sub Mist.kit q19 q15
     have q203 := fun (q199 : Tropic.Good Mist.kit true true q200) => have q201 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q200) (Tropic.Op.leSub Mist.kit q19 q15) q199 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q15 q19) hj q201 :)
     let q205 : ℝ := Tropic.Op.sub Mist.kit q19 q7
     let q208 : ℝ := Tropic.Op.sub Mist.kit q8 q7
     have q213 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (W x)
     have q215 := fun (q212 : ¬Tropic.Good Mist.kit true false (W x)) => @Iff.mp (0 < W x) (¬Tropic.Good Mist.kit true true (W x)) q213 (weight_pos cov x) (Tropic.Step.sign_cover _ _ q212)
     have q216 := Tropic.Step.prod_sign Mist.kit q12 (W x) q13 (@Eq.refl ℝ q13) false false (And.left (@Mist.Abs.basic K qi1 v c)) (Classical.byContradiction q215)
     have q217 := @Iff.mp (Tropic.Good Mist.kit true false q13) (Tropic.Good Mist.kit true false (W y)) (Mist.Rule.eq_sign _ _ false (Step.weight step)) q216
     have q231 := fun (q229 : Tropic.Good Mist.kit false false (W x)) => @Iff.mp (0 < W x) (¬Tropic.Good Mist.kit true true (W x)) q213 (weight_pos cov x) (Tropic.Step.of_zero Mist.kit (W x) true q229)
     have q234 := @Iff.mp (0 < d x y) (¬Tropic.Good Mist.kit true true (d x y)) q96 hxy
     have q235 := Tropic.Lin.ofGood _ _ true q14 true _ _ (@Tropic.spot_intro _ q34 49 _ 113 rfl rfl) (Mist.Rule.bridge_lr (d x y) q4 false q97 q234)
     have q241 := fun (q238 : ¬Tropic.Good Mist.kit true false q200) => have q239 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q200) (Tropic.Op.leSub Mist.kit q19 q15) (Tropic.Step.sign_cover _ _ q238) :);
       (Iff.mp (Tropic.Op.ltNot Mist.kit q15 q19) hj q239 :)
     have q248 := fun (q242 : Tropic.Good Mist.kit true true q15) => have q243 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit r q15 2 rfl) q242 :); have q244 := (@Iff.mp (Tropic.Good Mist.kit false false q15)
       (Tropic.Good Mist.kit false false r) (Tropic.Step.pow_zero_link Mist.kit r q15 3 rfl) q243 :); have q245 := (@Iff.mpr (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false r)
       (Tropic.Step.pow_zero_link Mist.kit r q4 7 rfl) q244 :); have q246 := (Mist.Rule.bridge_nn (d x y) q4 true q97 (Tropic.Step.of_zero Mist.kit q4 true q245) :);
       (@Iff.mp (0 < d x y) (¬Tropic.Good Mist.kit true true (d x y)) q96 hxy q246 :)
     have q249 := Mist.Rule.bridge_l q19 q15 false (Classical.byContradiction q241) q248
     have q250 := Tropic.Lin.ofGood _ _ true q14 false _ _ q78 q249
     have q251 := Tropic.spot_intro Mist.kit q34 52 q29 113 rfl rfl
     have q253 := Mist.Rule.eq_sign _ _ true (@Mist.Abs.mul K qi1 v t (DFunLike.coe L (f j)))
     let q256 : ℝ := Tropic.Op.sub Mist.kit q20 q22
     have q259 := Mist.Rule.eq_sign _ _ false (@Mist.Abs.mul K qi1 v t (DFunLike.coe L (f j)))
     have q260 := @Iff.mp (Tropic.Good Mist.kit true false q22) (Tropic.Good Mist.kit true false q24) q259 (@And.left _ _ (@Mist.Abs.basic K _ v _))
     have q266 := Mist.Rule.eq_sign _ _ true (@Mist.Abs.mul K qi1 v c (f j y))
     have q273 := Tropic.Step.prod_sign _ q3 _ q6 rfl false _ (@And.left _ _ (@Mist.Abs.basic K _ v _)) q217
     let q292 : ℝ := Tropic.Op.sub Mist.kit q2 q20
     have q295 := Tropic.Step.prod_sign _ q2 _ q7 rfl false _ (@And.left _ _ (@Mist.Abs.basic K _ v _)) (Classical.byContradiction q215)
     let q304 : ℝ := Tropic.Op.sub Mist.kit q22 q27
     have q317 := Tropic.Step.inv_good Mist.kit r (Tropic.Op.inv Mist.kit r) rfl false false
     have q321 := fun (q316 : Tropic.Good Mist.kit false false (Tropic.Op.inv Mist.kit r)) => have q318 := (@Iff.mpr (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false r) (Tropic.Step.pow_zero_link Mist.kit r q4 7 rfl)
       (Iff.mp q317 q316) :); have q319 := (Mist.Rule.bridge_nn (d x y) q4 true q97 (Tropic.Step.of_zero Mist.kit q4 true q318) :); (@Iff.mp (0 < d x y) (¬Tropic.Good Mist.kit true true (d x y)) q96 hxy q319 :)
     have q322 := Tropic.Step.prod_nz Mist.kit q11 (Tropic.Op.inv Mist.kit r) q30 (Tropic.Op.divRow Mist.kit q11 r) q184 q321
     have q323 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q11 r) q322
     have q324 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log (Tropic.Op.inv Mist.kit r))) (Real.log q30)) false q323
     have q325 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro _ q34 57 _ 113 rfl rfl) q324
     have q326 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 57)) q325 2
     have q328 := Tropic.Step.prod_sign _ q27 _ q28 rfl false _ (@And.left _ _ (@Mist.Abs.basic K _ v _)) (Classical.byContradiction q215)
     have q331 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q28 q31)) (Tropic.Op.leSub Mist.kit q28 q31) he
     have q334 := Tropic.spot_intro Mist.kit q34 40 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q16)) (Real.log q24)) 113 rfl rfl
     have q341 := Tropic.Op.ltNot Mist.kit r (Tropic.Step.one Mist.kit)
     have q342 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) r
     have q344 := fun (q340 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) r)) => have q343 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit
       (Tropic.Step.one Mist.kit) r)) q342 q340 :); (@Iff.mp (r < 1) _ q341 hs q343 :)
     have q345 := @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q176 hr
     have q346 := Mist.Rule.bridge_s (Tropic.Step.one Mist.kit) r false q344 q345
     have q434 := Tropic.spot_intro Mist.kit q34 15 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (d x y)) (Real.log r)) (Real.log q10)) 113 rfl rfl
     have q435 := Tropic.Step.prod_nz Mist.kit (d x y) r q10 rfl q103 q170
     have q436 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (d x y)) (Real.log r)) (Real.log q10)) true (Mist.Rule.log_mul _ _ _ rfl q435)
     have q442 := fun (q440 : Tropic.Good Mist.kit true true q10) => Tropic.Step.prod_nz Mist.kit (d x y) r q10 rfl q103 q170 (Tropic.Step.sign_zero _ _ q180 q440)
     have q443 := Tropic.Lin.ofGood _ _ true q9 true _ _ (@Tropic.spot_intro _ q34 17 _ 113 rfl rfl) (Mist.Rule.bridge_lr q10 q11 false q181 q442)
     have q444 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q67 q195) 3
     have q445 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 17))) q443 _ q444
     have q449 := fun (q447 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) r)) => @Iff.mp (r < 1) _ q341 hs (@Iff.mpr _ _ q342 (@Tropic.Step.sign_cover _ _ q447))
     have q450 := Mist.Rule.bridge_l (Tropic.Step.one Mist.kit) r false (Classical.byContradiction q449) q345
     have q451 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 24)) (Tropic.Lin.ofGood _ _ true q9 false _ _ q65 q450) 3
     have q454 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q34 _ (@Tropic.Lin.rscale _ q34 _ _ q35 _ _ q66 1 8 (@Mist.Rule.log_pow r 8))) 2
     have q455 := Tropic.Lin.rzPlus _ _ _ q454 _ (Tropic.Lin.radd _ _ _ _ q35 _ _ q36 _ _ q37 q38)
     have q456 := Tropic.Lin.rzPlus _ _ _ q455 _ (@Tropic.Lin.rzPlus _ q34 _ q39 _ q116)
     have q457 := Tropic.spot_intro Mist.kit q34 64 (Tropic.Op.sub Mist.kit (Real.log q19) (Real.log q7)) 113 rfl rfl
     have q458 := Tropic.Op.subRow Mist.kit (Real.log q19) (Real.log q7)
     have q459 := Tropic.Lin.radd _ _ _ _ q457 _ _ q113 _ _ q74 q458
     have q460 := Tropic.Lin.rzPlus _ _ _ q140 _ (Tropic.Lin.rzPlus _ _ _ q459 _ q80)
     have q461 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q34 _ (@Tropic.Lin.rzTimes _ q34 _ q69 12) _ q139) _ q460
     have q462 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q456 _ q461)
     have q463 := Tropic.Lin.plus _ _ _ _ _ q462 (Tropic.Pack.spot (Nat.pow 113 4)) q106
     have q470 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q67 q195) 12
     have q472 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 24)) (Tropic.Lin.ofGood _ _ true q9 false _ _ q65 q450) 12
     have q473 := Tropic.Lin.ofGood _ _ true q9 true _ _ (@Tropic.spot_intro _ q34 49 _ 113 rfl rfl) (Mist.Rule.bridge_lr (d x y) q4 false q97 q234)
     have q474 := Tropic.Lin.plus _ _ _ _ _ q472 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 49))) q473
     have q563 := fun (q481 : Tropic.Good Mist.kit true true q8) => have q486 := (fun (q484 : ¬Tropic.Good Mist.kit true true q7) => Mist.Rule.bridge_np q8 q7 false (Tropic.Op.maxX Mist.kit q7 q6) q484 q481 :); have q489 := (fun
       (q483 : Tropic.Good Mist.kit false false q205) => have q487 := (Mist.Rule.bridge_nn q19 q7 true (Tropic.Step.of_zero Mist.kit q205 true q483) (Classical.byContradiction q486) :); (Mist.Rule.bridge_pn q19 q15 false q203
       (Tropic.Step.pow_even Mist.kit r q15 2 rfl) q487 :) :); have q490 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q7 q17 q489) :); have q493 := (fun (q482 : Tropic.Good Mist.kit false false q16) =>
       have q491 := (Tropic.Step.prod_sign _ _ _ q17 rfl _ _ (Tropic.Step.of_zero Mist.kit q16 true q482) (Classical.byContradiction q215) :); (Mist.Rule.bridge_pn q19 q15 false q203 (Tropic.Step.pow_even Mist.kit r q15 2 rfl)
       (Mist.Rule.bridge_nn q19 q17 true q490 q491) :) :); have q494 := (Tropic.Step.prod_nz Mist.kit q16 (W x) q17 rfl q493 q231 :); have q495 := (Tropic.Step.of_zero Mist.kit q18 false (Mist.Rule.log_mul _ _ _ rfl q494) :);
       have q496 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 49))) q235 (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q197 q495) :); have q497 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q161 _ q188) _ (Tropic.Lin.plus _ _ _ _ _ q196 _ q496) :); have q505 := (fun (q502 : Tropic.Good Mist.kit true true q22) => have q503 := (Tropic.Step.sign_zero _ _ q260 (@Iff.mp _ _ q253 q502) :);
       (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q493 q503 :) :); have q516 := (fun (q514 : ¬Tropic.Good Mist.kit true true q6) => Mist.Rule.bridge_np q8 q6 false (Tropic.Op.maxY Mist.kit q7 q6) q514 q481 :);
       have q517 := (Tropic.Step.sign_zero _ _ q273 (Classical.byContradiction q516) :); have q526 := (fun (q508 : ¬Tropic.Good Mist.kit true true q25) => have q513 := (fun (q511 : Tropic.Good Mist.kit false false q3) =>
       have q512 := (Tropic.Step.prod_sign Mist.kit q12 q3 q25 (@Eq.refl ℝ q25) false true (And.left (@Mist.Abs.basic K qi1 v c)) (Tropic.Step.of_zero Mist.kit q3 true q511) :); (q508 q512 :) :); have q519 := (fun
       (q510 : ¬Tropic.Good Mist.kit false false (W y)) => Tropic.Step.prod_nz Mist.kit q3 (W y) q6 rfl q513 q510 q517 :); have q520 := (Tropic.Step.of_zero Mist.kit (W y) true (Classical.byContradiction q519) :); have q521 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true (W y)) (Mist.Rule.eq_sign _ _ true (Step.weight step)) q520 :); have q523 := (fun (q509 : ¬Tropic.Good Mist.kit false false q12) => Tropic.Step.prod_nz Mist.kit q12
       (W x) q13 rfl q509 q231 (Tropic.Step.sign_zero _ _ q216 q521) :); have q524 := (Tropic.Step.prod_left Mist.kit q12 q3 q25 rfl (Classical.byContradiction q523) :); (q508 (Tropic.Step.of_zero Mist.kit q25 true q524) :) :);
       have q527 := (@Iff.mpr (Tropic.Good Mist.kit true true q23) (Tropic.Good Mist.kit true true q25) q266 (Classical.byContradiction q526) :); have q533 := (Tropic.Step.sign_zero _ _ q295 (Classical.byContradiction q486) :);
       have q535 := (fun (q532 : ¬Tropic.Good Mist.kit false false q2) => Tropic.Step.prod_nz Mist.kit q2 (W x) q7 rfl q532 q231 q533 :); have q536 := (Tropic.Step.of_zero Mist.kit q2 true (Classical.byContradiction q535) :);
       have q538 := (fun (q506 : ¬Tropic.Good Mist.kit true true q20) => have q529 := (fun (q507 : q20 ≤ q23) => have q528 := (Mist.Rule.bridge_nn q20 q23 true (@Iff.mp _ _ (Tropic.Op.leSub Mist.kit q20 q23) q507) q527 :); (q506 q528 :) :);
       have q530 := (Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.sub K _ v _ _ qi2)) q529 :); have q531 := (@Iff.mp _ (Tropic.Good Mist.kit false false q292) (Tropic.Op.eqSub Mist.kit q2 q20) q530 :); (Mist.Rule.bridge_np q2 q20 false
       (Tropic.Step.of_zero Mist.kit q292 false q531) q506 q536 :) :); have q540 := (fun (q499 : ¬q22 ≤ q27) => have q500 := (Tropic.Op.orElim _ _ (@And.left _ _ (@And.right _ _ (@Mist.Ultra.sub K _ v _ _ qi2))) q499 :);
       have q501 := (@Iff.mp _ (Tropic.Good Mist.kit false false q256) (Tropic.Op.eqSub Mist.kit q20 q22) q500 :); (Mist.Rule.bridge_np q20 q22 false (Tropic.Step.of_zero Mist.kit q256 false q501) q505
       (Classical.byContradiction q538) :) :); have q541 := (@Iff.mp _ (Tropic.Good Mist.kit true true q304) (Tropic.Op.leSub Mist.kit q22 q27) (Classical.byContradiction q540) :); have q545 := (fun
       (q498 : Tropic.Good Mist.kit false false q27) => have q542 := (Mist.Rule.bridge_nn q22 q27 true q541 (Tropic.Step.of_zero Mist.kit q27 true q498) :); have q543 := (@Iff.mp (Tropic.Good Mist.kit true true q22)
       (Tropic.Good Mist.kit true true q24) q253 q542 :); (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q493 (Tropic.Step.sign_zero _ _ q260 q543) :) :); have q546 := (Tropic.Step.prod_nz Mist.kit q27 (W x) q28 rfl q545 q231 :);
       have q547 := (Tropic.Step.of_zero Mist.kit q29 true (Mist.Rule.log_mul _ _ _ rfl q546) :); have q548 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 33)) q250 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 52)))
       (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q251 q547) :); have q549 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q7 q17 q489) :); have q550 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q19)
       (Real.log q17)) true q549 :); have q551 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 31))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q72 q550) _ q548 :); have q554 := (fun
       (q552 : Tropic.Good Mist.kit true true q28) => Tropic.Step.prod_nz Mist.kit q27 (W x) q28 rfl q545 q231 (Tropic.Step.sign_zero _ _ q328 q552) :); have q555 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q150
       (Mist.Rule.bridge_lr q28 q31 false q331 q554) :); have q556 := (Tropic.Lin.plus _ _ _ _ _ q326 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 60))) q555 :); have q557 := (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q493 :);
       have q558 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q16)) (Real.log q24)) true (Mist.Rule.log_mul _ _ _ rfl q557) :);
       have q559 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q155 (Mist.Rule.bridge_lr q22 q27 false q541 q505) :); have q560 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 61))) q559 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 40))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q334 q558) :); have q561 := (Tropic.Lin.plus _ _ _ _ _ q551 _ (Tropic.Lin.plus _ _ _ _ _ q556 _ q560) :);
       (Tropic.Lin.finish Mist.kit q34 true q14 true (Tropic.Pack.spot (Nat.pow 113 24)) q65 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 45)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 46)) (Tropic.Pack.spot
          (Nat.pow 113 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 45)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 48)) (Tropic.Pack.spot (Nat.pow 113 2))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 113 47)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 24)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25))))))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 49)) (Tropic.Pack.spot (Nat.pow 113 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 2)))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 27))
          (Tropic.Pack.spot (Nat.pow 113 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Pack.spot
          (Nat.pow 113 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 31)) (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 113 32)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.spot (Nat.pow 113 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32)))))))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 50)) (Tropic.Pack.spot (Nat.pow 113 20))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 113 51))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 52)) (Tropic.Pack.spot (Nat.pow 113 53))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 51))))) (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 54)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 55))))) 2) (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 54))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 56)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 57)) (Tropic.Pack.spot (Nat.pow 113 58))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 56))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 59)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 58)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 60))
          (Tropic.Pack.spot (Nat.pow 113 59))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 53)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 61)) (Tropic.Pack.spot (Nat.pow 113 50))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 113 35)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 27))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 113 39))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 40)) (Tropic.Pack.spot (Nat.pow 113 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 39)))) (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 113 35)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 41))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 55))) 2) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 113 46))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 48))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 113 49))) (Tropic.Pack.spot (Nat.pow 113 29))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 31))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 113 52))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 57)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 60)))) (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 113 61))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 40))))))) (Tropic.Lin.plus _ _ _ _ _ q497 _ q561) 0 (@Tropic.checked _ q34 _ 113 rfl rfl) q346 :)
     have q1053 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 15))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q434 q436) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 17))) q443
     have q1293 := Tropic.spot_intro Mist.kit q34 43 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q3)) (Real.log q25)) 113 rfl rfl
     have q1301 := fun (q1 : (¬r ^ 8 * d x y ≤ max (q2 * W x) (q3 * W y) :)) => have q480 := (fun (q478 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q8)) => have q479 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
       (Tropic.Op.sub Mist.kit q5 q8)) (Tropic.Op.leSub Mist.kit q5 q8) q478 :); (q1 q479 :) :); have q565 := (fun (q453 : Tropic.Good Mist.kit false false q205) => have q467 := (fun (q464 : Tropic.Good Mist.kit true true q7) =>
       have q465 := (Mist.Rule.bridge_nn q19 q7 true (Tropic.Step.of_zero Mist.kit q205 true q453) q464 :); (Mist.Rule.bridge_pn q19 q15 false q203 (Tropic.Step.pow_even Mist.kit r q15 2 rfl) q465 :) :);
       have q468 := (Mist.Rule.bridge_l q8 q7 false (Tropic.Op.maxX Mist.kit q7 q6) q467 :); have q469 := (Tropic.Lin.ofGood _ _ true q9 false _ _ q112 q468 :); have q471 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 113 62)) q469 _ q470 :); have q475 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q19) (Real.log q7)) true (Mist.Rule.bridge_eq _ _ q453) :); have q476 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 64))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q457 q475) (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Lin.ofGood _ _ true q9 false _ _ q78 q249) :); have q477 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q463 _ q471) _ (Tropic.Lin.plus _ _ _ _ _ q474 _ q476) :); (Tropic.Lin.finish Mist.kit q34 true q9 true (Tropic.Pack.spot (Nat.pow 113 13)) (Tropic.spot_intro Mist.kit q34 13 q9 113 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 0)) 1)
       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 8)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 0)) (Tropic.Pack.spot (Nat.pow 113 2))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 4)) (Tropic.Pack.spot (Nat.pow 113 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 3)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 62)) (Tropic.Pack.spot (Nat.pow 113 63))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 12))))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 13)) (Tropic.Pack.spot (Nat.pow 113 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 5)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 24)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25))))) 12) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 113 49)) (Tropic.Pack.spot (Nat.pow 113 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 26)) 1)
       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 64)) (Tropic.Pack.spot (Nat.pow 113 63))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 32)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.spot (Nat.pow 113 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32)))))))))
       (Tropic.Pack.spot (Nat.pow 113 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 62)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25))) 12))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 113 24)) 12) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 49)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 64))) (Tropic.Pack.spot (Nat.pow 113 33))))) q477 0
       (@Tropic.checked _ q34 _ 113 rfl rfl) (Mist.Rule.bridge_s q5 q8 false q480 q563) :) :); have q566 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q7 q17 q565) :); have q569 := (fun
       (q452 : Tropic.Good Mist.kit false false q16) => have q567 := (Tropic.Step.prod_sign _ _ _ q17 rfl _ _ (Tropic.Step.of_zero Mist.kit q16 true q452) (Classical.byContradiction q215) :); (Mist.Rule.bridge_pn q19 q15 false q203
       (Tropic.Step.pow_even Mist.kit r q15 2 rfl) (Mist.Rule.bridge_nn q19 q17 true q566 q567) :) :); have q570 := (Tropic.Step.prod_nz Mist.kit q16 (W x) q17 rfl q569 q231 :); have q571 := (Tropic.Step.of_zero Mist.kit q18 false
       (Mist.Rule.log_mul _ _ _ rfl q570) :); have q572 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q7 q17 q565) :); have q573 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q19) (Real.log q17)) true q572 :);
       have q574 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q197 q571) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 31))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q72 q573) :);
       have q582 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 49))) q235 (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q197 q571) :); have q583 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q161 _ q188) _ (Tropic.Lin.plus _ _ _ _ _ q196 _ q582) :); have q593 := (fun (q590 : Tropic.Good Mist.kit true true q22) => have q591 := (Tropic.Step.sign_zero _ _ q260 (@Iff.mp _ _ q253 q590) :);
       (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q569 q591 :) :); have q596 := (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q569 :); have q597 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q11) (Real.log q16)) (Real.log q24)) true (Mist.Rule.log_mul _ _ _ rfl q596) :); have q604 := (fun (q575 : q22 ≤ q27) => have q580 := (fun (q576 : Tropic.Good Mist.kit false false q27) =>
       have q577 := (Mist.Rule.bridge_nn q22 q27 true (@Iff.mp _ _ (Tropic.Op.leSub Mist.kit q22 q27) q575) (Tropic.Step.of_zero Mist.kit q27 true q576) :); have q578 := (@Iff.mp (Tropic.Good Mist.kit true true q22)
       (Tropic.Good Mist.kit true true q24) q253 q577 :); (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q569 (Tropic.Step.sign_zero _ _ q260 q578) :) :); have q584 := (Tropic.Step.prod_nz Mist.kit q27 (W x) q28 rfl q580 q231 :);
       have q585 := (Tropic.Step.of_zero Mist.kit q29 true (Mist.Rule.log_mul _ _ _ rfl q584) :); have q586 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 33)) q250 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 52)))
       (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q251 q585) :); have q587 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 31))) (@Tropic.Lin.ofGood _ q34 _ q14 _ _ _ q72 q573) _ q586 :);
       have q594 := (Mist.Rule.bridge_lr q22 q27 false (@Iff.mp _ _ (Tropic.Op.leSub Mist.kit q22 q27) q575) q593 :); have q595 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q155 q594 :); have q598 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 61))) q595 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 40))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q334 q597) :); have q601 := (fun (q581 : ¬Tropic.Good Mist.kit true true q28) =>
       have q588 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q150 (Mist.Rule.bridge_lr q28 q31 false q331 q581) :); have q589 := (Tropic.Lin.plus _ _ _ _ _ q326 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 60))) q588 :);
       have q599 := (Tropic.Lin.plus _ _ _ _ _ q587 _ (Tropic.Lin.plus _ _ _ _ _ q589 _ q598) :); (Tropic.Lin.finish Mist.kit q34 true q14 true (Tropic.Pack.spot (Nat.pow 113 24)) q65 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 113 1)) 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 45)))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 46)) (Tropic.Pack.spot (Nat.pow 113 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 45)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 113 48)) (Tropic.Pack.spot (Nat.pow 113 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 47)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 24))
       (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 49)) (Tropic.Pack.spot
       (Nat.pow 113 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 113 1)) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 27)) (Tropic.Pack.spot (Nat.pow 113 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28)))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 113 31)) (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33))
       (Tropic.Pack.spot (Nat.pow 113 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 113 50)) (Tropic.Pack.spot (Nat.pow 113 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 51))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 52)) (Tropic.Pack.spot (Nat.pow 113 53)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 51))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 54)) (Tropic.Pack.spot (Nat.pow 113 1)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 55))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 54))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 56)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 57)) (Tropic.Pack.spot (Nat.pow 113 58))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 56))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 59)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 113 58)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 60)) (Tropic.Pack.spot (Nat.pow 113 59))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 53)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 61)) (Tropic.Pack.spot (Nat.pow 113 50))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 35)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 39))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 40))
       (Tropic.Pack.spot (Nat.pow 113 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 39)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 35)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 41))))))))) (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 55))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 46))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 48)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 49))) (Tropic.Pack.spot (Nat.pow 113 29))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 31))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 52))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 113 57)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 60)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 61))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 40)))))))
       (Tropic.Lin.plus _ _ _ _ _ q583 _ q599) 0 (@Tropic.checked _ q34 _ 113 rfl rfl) q346 :) :); have q602 := (Tropic.Step.sign_zero _ _ q328 (Classical.byContradiction q601) :); (Tropic.Step.prod_nz Mist.kit q27
       (W x) q28 rfl q580 q231 q602 :) :); have q605 := (Tropic.Op.orElim _ _ (@And.left _ _ (@And.right _ _ (@Mist.Ultra.sub K _ v _ _ qi2))) q604 :); have q606 := (@Iff.mp _ (Tropic.Good Mist.kit false false q256)
       (Tropic.Op.eqSub Mist.kit q20 q22) q605 :); have q607 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q21 (Real.log q22)) false (Mist.Rule.bridge_eq _ _ q606) :); have q608 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 113 33)) (Tropic.Lin.ofGood _ _ true q9 false _ _ q78 q249) (Tropic.Pack.spot (Nat.pow 113 34)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q82 q607) :); have q635 := (fun (q108 : Tropic.Good Mist.kit false false q3) =>
       have q218 := (Tropic.Step.prod_sign _ _ _ q6 rfl _ _ (Tropic.Step.of_zero Mist.kit q3 true q108) q217 :); have q348 := (fun (q207 : ¬Tropic.Good Mist.kit false false q208) => have q219 := (Tropic.Step.of_zero _ _ true
       (Tropic.Op.maxComp Mist.kit q7 q6 q207) :); have q221 := (fun (q211 : ¬Tropic.Good Mist.kit true true q7) => Mist.Rule.bridge_np q8 q7 false (Tropic.Op.maxX Mist.kit q7 q6) q211 (Mist.Rule.bridge_nn q8 q6 true q219 q218) :);
       have q224 := (fun (q210 : Tropic.Good Mist.kit false false q205) => have q222 := (Mist.Rule.bridge_nn q19 q7 true (Tropic.Step.of_zero Mist.kit q205 true q210) (Classical.byContradiction q221) :);
       (Mist.Rule.bridge_pn q19 q15 false q203 (Tropic.Step.pow_even Mist.kit r q15 2 rfl) q222 :) :); have q225 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q7 q17 q224) :); have q228 := (fun
       (q209 : Tropic.Good Mist.kit false false q16) => have q226 := (Tropic.Step.prod_sign _ _ _ q17 rfl _ _ (Tropic.Step.of_zero Mist.kit q16 true q209) (Classical.byContradiction q215) :); (Mist.Rule.bridge_pn q19 q15 false q203
       (Tropic.Step.pow_even Mist.kit r q15 2 rfl) (Mist.Rule.bridge_nn q19 q17 true q225 q226) :) :); have q232 := (Tropic.Step.prod_nz Mist.kit q16 (W x) q17 rfl q228 q231 :); have q233 := (Tropic.Step.of_zero Mist.kit q18 false
       (Mist.Rule.log_mul _ _ _ rfl q232) :); have q236 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 49))) q235 (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q197 q233) :);
       have q237 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q161 _ q188) _ (Tropic.Lin.plus _ _ _ _ _ q196 _ q236) :); have q263 := (fun (q258 : Tropic.Good Mist.kit true true q22) => have q261 := (@Iff.mp
       (Tropic.Good Mist.kit true true q22) (Tropic.Good Mist.kit true true q24) q253 q258 :); (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q228 (Tropic.Step.sign_zero _ _ q260 q261) :) :); have q276 := (fun
       (q274 : ¬Tropic.Good Mist.kit true true q6) => Mist.Rule.bridge_np q8 q6 false (Tropic.Op.maxY Mist.kit q7 q6) q274 (Mist.Rule.bridge_nn q8 q6 true q219 q218) :); have q277 := (Tropic.Step.sign_zero _ _ q273
       (Classical.byContradiction q276) :); have q286 := (fun (q267 : ¬Tropic.Good Mist.kit true true q25) => have q272 := (fun (q270 : Tropic.Good Mist.kit false false q3) => have q271 := (Tropic.Step.prod_sign Mist.kit q12 q3 q25
       (@Eq.refl ℝ q25) false true (And.left (@Mist.Abs.basic K qi1 v c)) (Tropic.Step.of_zero Mist.kit q3 true q270) :); (q267 q271 :) :); have q279 := (fun (q269 : ¬Tropic.Good Mist.kit false false (W y)) =>
       Tropic.Step.prod_nz Mist.kit q3 (W y) q6 rfl q272 q269 q277 :); have q280 := (Tropic.Step.of_zero Mist.kit (W y) true (Classical.byContradiction q279) :); have q281 := (@Iff.mpr (Tropic.Good Mist.kit true true q13)
       (Tropic.Good Mist.kit true true (W y)) (Mist.Rule.eq_sign _ _ true (Step.weight step)) q280 :); have q283 := (fun (q268 : ¬Tropic.Good Mist.kit false false q12) => Tropic.Step.prod_nz Mist.kit q12 (W x) q13 rfl q268 q231
       (Tropic.Step.sign_zero _ _ q216 q281) :); have q284 := (Tropic.Step.prod_left Mist.kit q12 q3 q25 rfl (Classical.byContradiction q283) :); (q267 (Tropic.Step.of_zero Mist.kit q25 true q284) :) :); have q287 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q23) (Tropic.Good Mist.kit true true q25) q266 (Classical.byContradiction q286) :); have q296 := (Tropic.Step.sign_zero _ _ q295 (Classical.byContradiction q221) :); have q298 := (fun
       (q294 : ¬Tropic.Good Mist.kit false false q2) => Tropic.Step.prod_nz Mist.kit q2 (W x) q7 rfl q294 q231 q296 :); have q299 := (Tropic.Step.of_zero Mist.kit q2 true (Classical.byContradiction q298) :); have q301 := (fun
       (q264 : ¬Tropic.Good Mist.kit true true q20) => have q290 := (fun (q265 : q20 ≤ q23) => have q288 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q20 q23)) (Tropic.Op.leSub Mist.kit q20 q23) q265 :); (q264
       (Mist.Rule.bridge_nn q20 q23 true q288 q287) :) :); have q291 := (Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.sub K _ v _ _ qi2)) q290 :); have q293 := (@Iff.mp _ (Tropic.Good Mist.kit false false q292)
       (Tropic.Op.eqSub Mist.kit q2 q20) q291 :); (Mist.Rule.bridge_np q2 q20 false (Tropic.Step.of_zero Mist.kit q292 false q293) q264 q299 :) :); have q303 := (fun (q254 : ¬q22 ≤ q27) => have q255 := (Tropic.Op.orElim _ _ (@And.left _ _
       (@And.right _ _ (@Mist.Ultra.sub K _ v _ _ qi2))) q254 :); have q257 := (@Iff.mp _ (Tropic.Good Mist.kit false false q256) (Tropic.Op.eqSub Mist.kit q20 q22) q255 :); (Mist.Rule.bridge_np q20 q22 false
       (Tropic.Step.of_zero Mist.kit q256 false q257) q263 (Classical.byContradiction q301) :) :); have q305 := (@Iff.mp _ (Tropic.Good Mist.kit true true q304) (Tropic.Op.leSub Mist.kit q22 q27) (Classical.byContradiction q303) :);
       have q309 := (fun (q252 : Tropic.Good Mist.kit false false q27) => have q306 := (Mist.Rule.bridge_nn q22 q27 true q305 (Tropic.Step.of_zero Mist.kit q27 true q252) :); have q307 := (@Iff.mp (Tropic.Good Mist.kit true true q22)
       (Tropic.Good Mist.kit true true q24) q253 q306 :); (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q228 (Tropic.Step.sign_zero _ _ q260 q307) :) :); have q310 := (Tropic.Step.prod_nz Mist.kit q27 (W x) q28 rfl q309 q231 :);
       have q311 := (Tropic.Step.of_zero Mist.kit q29 true (Mist.Rule.log_mul _ _ _ rfl q310) :); have q312 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 33)) q250 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 52)))
       (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q251 q311) :); have q313 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q7 q17 q224) :); have q314 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q19)
       (Real.log q17)) true q313 :); have q315 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 31))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q72 q314) _ q312 :); have q330 := (fun
       (q327 : Tropic.Good Mist.kit true true q28) => Tropic.Step.prod_nz Mist.kit q27 (W x) q28 rfl q309 q231 (Tropic.Step.sign_zero _ _ q328 q327) :); have q332 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q150
       (Mist.Rule.bridge_lr q28 q31 false q331 q330) :); have q333 := (Tropic.Lin.plus _ _ _ _ _ q326 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 60))) q332 :); have q335 := (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q228 :);
       have q336 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q16)) (Real.log q24)) true (Mist.Rule.log_mul _ _ _ rfl q335) :);
       have q337 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q155 (Mist.Rule.bridge_lr q22 q27 false q305 q263) :); have q338 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 61))) q337 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 40))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q334 q336) :); have q339 := (Tropic.Lin.plus _ _ _ _ _ q315 _ (Tropic.Lin.plus _ _ _ _ _ q333 _ q338) :); (Tropic.Lin.finish Mist.kit q34 true q14 true
       (Tropic.Pack.spot (Nat.pow 113 24)) q65 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 113 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot
       (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 45)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 46)) (Tropic.Pack.spot (Nat.pow 113 47))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 45)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 48)) (Tropic.Pack.spot (Nat.pow 113 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 47))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 24)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 49)) (Tropic.Pack.spot (Nat.pow 113 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 113 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 27)) (Tropic.Pack.spot (Nat.pow 113 20)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 31)) (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.spot (Nat.pow 113 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32))))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 50)) (Tropic.Pack.spot (Nat.pow 113 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 51))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 52)) (Tropic.Pack.spot (Nat.pow 113 53))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 51))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 54)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 55))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 54))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 56)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 113 57)) (Tropic.Pack.spot (Nat.pow 113 58))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 56))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 113 59)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 58)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 60)) (Tropic.Pack.spot (Nat.pow 113 59)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 53)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 61)) (Tropic.Pack.spot (Nat.pow 113 50))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 35))))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 39))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 40)) (Tropic.Pack.spot (Nat.pow 113 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 39)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 35))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 41))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 55))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 46))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 48))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 49))) (Tropic.Pack.spot
       (Nat.pow 113 29))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 31))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 52)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 57)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 60)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 61)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 40))))))) (Tropic.Lin.plus _ _ _ _ _ q237 _ q339) 0 (@Tropic.checked _ q34 _ 113 rfl rfl) q346 :) :); have q349 := (Tropic.Step.of_zero Mist.kit q208 true
       (Classical.byContradiction q348) :); have q429 := (fun (q129 : Tropic.Good Mist.kit false false q2) => have q350 := (Tropic.Step.prod_sign _ _ _ q7 rfl _ _ (Tropic.Step.of_zero Mist.kit q2 true q129)
       (Classical.byContradiction q215) :); have q352 := (fun (q206 : ¬Tropic.Good Mist.kit true true q7) => Mist.Rule.bridge_np q8 q7 false (Tropic.Op.maxX Mist.kit q7 q6) q206 (Mist.Rule.bridge_nn q8 q7 true q349 q350) :);
       have q355 := (fun (q204 : Tropic.Good Mist.kit false false q205) => have q353 := (Mist.Rule.bridge_nn q19 q7 true (Tropic.Step.of_zero Mist.kit q205 true q204) (Classical.byContradiction q352) :);
       (Mist.Rule.bridge_pn q19 q15 false q203 (Tropic.Step.pow_even Mist.kit r q15 2 rfl) q353 :) :); have q356 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q7 q17 q355) :); have q359 := (fun
       (q198 : Tropic.Good Mist.kit false false q16) => have q357 := (Tropic.Step.prod_sign _ _ _ q17 rfl _ _ (Tropic.Step.of_zero Mist.kit q16 true q198) (Classical.byContradiction q215) :); (Mist.Rule.bridge_pn q19 q15 false q203
       (Tropic.Step.pow_even Mist.kit r q15 2 rfl) (Mist.Rule.bridge_nn q19 q17 true q356 q357) :) :); have q360 := (Tropic.Step.prod_nz Mist.kit q16 (W x) q17 rfl q359 q231 :); have q361 := (Tropic.Step.of_zero Mist.kit q18 false
       (Mist.Rule.log_mul _ _ _ rfl q360) :); have q362 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 49))) q235 (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q197 q361) :);
       have q363 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q161 _ q188) _ (Tropic.Lin.plus _ _ _ _ _ q196 _ q362) :); have q371 := (fun (q368 : Tropic.Good Mist.kit true true q22) =>
       have q369 := (Tropic.Step.sign_zero _ _ q260 (@Iff.mp _ _ q253 q368) :); (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q359 q369 :) :); have q382 := (fun (q380 : ¬Tropic.Good Mist.kit true true q6) =>
       Mist.Rule.bridge_np q8 q6 false (Tropic.Op.maxY Mist.kit q7 q6) q380 (Mist.Rule.bridge_nn q8 q7 true q349 q350) :); have q383 := (Tropic.Step.sign_zero _ _ q273 (Classical.byContradiction q382) :); have q392 := (fun
       (q374 : ¬Tropic.Good Mist.kit true true q25) => have q379 := (fun (q377 : Tropic.Good Mist.kit false false q3) => have q378 := (Tropic.Step.prod_sign Mist.kit q12 q3 q25 (@Eq.refl ℝ q25) false true (And.left
       (@Mist.Abs.basic K qi1 v c)) (Tropic.Step.of_zero Mist.kit q3 true q377) :); (q374 q378 :) :); have q385 := (fun (q376 : ¬Tropic.Good Mist.kit false false (W y)) => Tropic.Step.prod_nz Mist.kit q3 (W y) q6 rfl q379 q376 q383 :);
       have q386 := (Tropic.Step.of_zero Mist.kit (W y) true (Classical.byContradiction q385) :); have q387 := (@Iff.mpr (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true (W y)) (Mist.Rule.eq_sign _ _ true
       (Step.weight step)) q386 :); have q389 := (fun (q375 : ¬Tropic.Good Mist.kit false false q12) => Tropic.Step.prod_nz Mist.kit q12 (W x) q13 rfl q375 q231 (Tropic.Step.sign_zero _ _ q216 q387) :);
       have q390 := (Tropic.Step.prod_left Mist.kit q12 q3 q25 rfl (Classical.byContradiction q389) :); (q374 (Tropic.Step.of_zero Mist.kit q25 true q390) :) :); have q393 := (@Iff.mpr (Tropic.Good Mist.kit true true q23)
       (Tropic.Good Mist.kit true true q25) q266 (Classical.byContradiction q392) :); have q399 := (Tropic.Step.sign_zero _ _ q295 (Classical.byContradiction q352) :); have q401 := (fun (q398 : ¬Tropic.Good Mist.kit false false q2) =>
       Tropic.Step.prod_nz Mist.kit q2 (W x) q7 rfl q398 q231 q399 :); have q402 := (Tropic.Step.of_zero Mist.kit q2 true (Classical.byContradiction q401) :); have q404 := (fun (q372 : ¬Tropic.Good Mist.kit true true q20) =>
       have q395 := (fun (q373 : q20 ≤ q23) => have q394 := (Mist.Rule.bridge_nn q20 q23 true (@Iff.mp _ _ (Tropic.Op.leSub Mist.kit q20 q23) q373) q393 :); (q372 q394 :) :); have q396 := (Tropic.Op.orElim _ _ (@And.left _ _
       (@Mist.Ultra.sub K _ v _ _ qi2)) q395 :); have q397 := (@Iff.mp _ (Tropic.Good Mist.kit false false q292) (Tropic.Op.eqSub Mist.kit q2 q20) q396 :); (Mist.Rule.bridge_np q2 q20 false
       (Tropic.Step.of_zero Mist.kit q292 false q397) q372 q402 :) :); have q406 := (fun (q365 : ¬q22 ≤ q27) => have q366 := (Tropic.Op.orElim _ _ (@And.left _ _ (@And.right _ _ (@Mist.Ultra.sub K _ v _ _ qi2))) q365 :);
       have q367 := (@Iff.mp _ (Tropic.Good Mist.kit false false q256) (Tropic.Op.eqSub Mist.kit q20 q22) q366 :); (Mist.Rule.bridge_np q20 q22 false (Tropic.Step.of_zero Mist.kit q256 false q367) q371
       (Classical.byContradiction q404) :) :); have q407 := (@Iff.mp _ (Tropic.Good Mist.kit true true q304) (Tropic.Op.leSub Mist.kit q22 q27) (Classical.byContradiction q406) :); have q411 := (fun
       (q364 : Tropic.Good Mist.kit false false q27) => have q408 := (Mist.Rule.bridge_nn q22 q27 true q407 (Tropic.Step.of_zero Mist.kit q27 true q364) :); have q409 := (@Iff.mp (Tropic.Good Mist.kit true true q22)
       (Tropic.Good Mist.kit true true q24) q253 q408 :); (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q359 (Tropic.Step.sign_zero _ _ q260 q409) :) :); have q412 := (Tropic.Step.prod_nz Mist.kit q27 (W x) q28 rfl q411 q231 :);
       have q413 := (Tropic.Step.of_zero Mist.kit q29 true (Mist.Rule.log_mul _ _ _ rfl q412) :); have q414 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 33)) q250 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 52)))
       (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q251 q413) :); have q415 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q7 q17 q355) :); have q416 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q19)
       (Real.log q17)) true q415 :); have q417 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 31))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q72 q416) _ q414 :); have q420 := (fun
       (q418 : Tropic.Good Mist.kit true true q28) => Tropic.Step.prod_nz Mist.kit q27 (W x) q28 rfl q411 q231 (Tropic.Step.sign_zero _ _ q328 q418) :); have q421 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q150
       (Mist.Rule.bridge_lr q28 q31 false q331 q420) :); have q422 := (Tropic.Lin.plus _ _ _ _ _ q326 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 60))) q421 :); have q423 := (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q359 :);
       have q424 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q16)) (Real.log q24)) true (Mist.Rule.log_mul _ _ _ rfl q423) :);
       have q425 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q155 (Mist.Rule.bridge_lr q22 q27 false q407 q371) :); have q426 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 61))) q425 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 40))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q334 q424) :); have q427 := (Tropic.Lin.plus _ _ _ _ _ q417 _ (Tropic.Lin.plus _ _ _ _ _ q422 _ q426) :); (Tropic.Lin.finish Mist.kit q34 true q14 true
       (Tropic.Pack.spot (Nat.pow 113 24)) q65 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 113 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot
       (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 45)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 46)) (Tropic.Pack.spot (Nat.pow 113 47))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 45)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 48)) (Tropic.Pack.spot (Nat.pow 113 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 47))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 24)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 49)) (Tropic.Pack.spot (Nat.pow 113 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 113 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 27)) (Tropic.Pack.spot (Nat.pow 113 20)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 31)) (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.spot (Nat.pow 113 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32))))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 50)) (Tropic.Pack.spot (Nat.pow 113 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 51))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 52)) (Tropic.Pack.spot (Nat.pow 113 53))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 51))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 54)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 55))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 54))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 56)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 113 57)) (Tropic.Pack.spot (Nat.pow 113 58))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 56))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 113 59)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 58)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 60)) (Tropic.Pack.spot (Nat.pow 113 59)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 53)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 61)) (Tropic.Pack.spot (Nat.pow 113 50))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 35))))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 39))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 40)) (Tropic.Pack.spot (Nat.pow 113 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 39)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 35))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 41))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 55))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 46))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 48))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 49))) (Tropic.Pack.spot
       (Nat.pow 113 29))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 31))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 52)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 57)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 60)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 61)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 40))))))) (Tropic.Lin.plus _ _ _ _ _ q363 _ q427) 0 (@Tropic.checked _ q34 _ 113 rfl rfl) q346 :) :); have q430 := (Tropic.Step.prod_nz Mist.kit q2 (W x) q7 rfl q429 q231 :);
       have q431 := (Tropic.Step.of_zero Mist.kit q32 true (Mist.Rule.log_mul _ _ _ rfl q430) :); have q432 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 4)) q106 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 67)))
       (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q128 q431) :); have q433 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q127) _ q432 :); have q437 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q348) :);
       have q438 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q7)) false q437 :); have q439 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 62)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q112 q438)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 15))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q434 q436) :); have q446 := (Tropic.Lin.plus _ _ _ _ _ q433 _ (Tropic.Lin.plus _ _ _ _ _ q439 _ q445) :); have q624 := (fun
       (q610 : ¬Tropic.Good Mist.kit true true q25) => have q615 := (fun (q613 : Tropic.Good Mist.kit false false q3) => have q614 := (Tropic.Step.prod_sign Mist.kit q12 q3 q25 (@Eq.refl ℝ q25) false true (And.left
       (@Mist.Abs.basic K qi1 v c)) (Tropic.Step.of_zero Mist.kit q3 true q613) :); (q610 q614 :) :); have q617 := (fun (q612 : ¬Tropic.Good Mist.kit false false (W y)) => Tropic.Step.prod_nz Mist.kit q3 (W y) q6 rfl q615 q612
       (Tropic.Step.sign_zero _ _ q273 q218) :); have q618 := (Tropic.Step.of_zero Mist.kit (W y) true (Classical.byContradiction q617) :); have q619 := (@Iff.mpr (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true (W y))
       (Mist.Rule.eq_sign _ _ true (Step.weight step)) q618 :); have q621 := (fun (q611 : ¬Tropic.Good Mist.kit false false q12) => Tropic.Step.prod_nz Mist.kit q12 (W x) q13 rfl q611 q231 (Tropic.Step.sign_zero _ _ q216 q619) :);
       have q622 := (Tropic.Step.prod_left Mist.kit q12 q3 q25 rfl (Classical.byContradiction q621) :); (q610 (Tropic.Step.of_zero Mist.kit q25 true q622) :) :); have q625 := (@Iff.mpr (Tropic.Good Mist.kit true true q23)
       (Tropic.Good Mist.kit true true q25) q266 (Classical.byContradiction q624) :); have q628 := (fun (q609 : q20 ≤ q23) => have q626 := (Mist.Rule.bridge_nn q20 q23 true (@Iff.mp _ _ (Tropic.Op.leSub Mist.kit q20 q23) q609) q625 :);
       (Mist.Rule.bridge_np q20 q22 false (Tropic.Step.of_zero Mist.kit q256 false q606) q593 q626 :) :); have q629 := (Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.sub K _ v _ _ qi2)) q628 :); have q630 := (@Iff.mp _
       (Tropic.Good Mist.kit false false q292) (Tropic.Op.eqSub Mist.kit q2 q20) q629 :); have q631 := (Tropic.Step.of_zero Mist.kit q33 false (Mist.Rule.bridge_eq _ _ q630) :); have q632 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 113 68)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q120 q631) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 40))) (@Tropic.Lin.ofGood _ q34 _ q9 _ _ _ q334 q597) :); have q633 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q451 _ q574) _ (Tropic.Lin.plus _ _ _ _ _ q608 _ q632) :); (Tropic.Lin.finish Mist.kit q34 true q9 true (Tropic.Pack.spot (Nat.pow 113 13)) (Tropic.spot_intro Mist.kit q34 13 q9 113 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 0)) 1)
       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 0)) (Tropic.Pack.spot (Nat.pow 113 2))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 4)) (Tropic.Pack.spot (Nat.pow 113 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 3)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 65)) (Tropic.Pack.spot (Nat.pow 113 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 66))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 67)) (Tropic.Pack.spot (Nat.pow 113 63))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 66))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 62)) (Tropic.Pack.spot (Nat.pow 113 63))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 113 13)) (Tropic.Pack.spot (Nat.pow 113 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 2))
       (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 15)) (Tropic.Pack.spot (Nat.pow 113 16)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 17)) (Tropic.Pack.spot (Nat.pow 113 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 16))))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 24)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 25))))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 27)) (Tropic.Pack.spot (Nat.pow 113 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 31)) (Tropic.Pack.spot
       (Nat.pow 113 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.spot
       (Nat.pow 113 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 34)) (Tropic.Pack.spot (Nat.pow 113 35)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 36))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 68)) (Tropic.Pack.spot (Nat.pow 113 36))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 65))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 39)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 40)) (Tropic.Pack.spot (Nat.pow 113 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 39)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 113 35)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 41))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 67))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 113 62)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 17))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 25))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 24)) 3) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 31)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.spot (Nat.pow 113 34))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 68)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 40)))))))
       (Tropic.Lin.plus _ _ _ _ _ q446 _ q633) 0 (@Tropic.checked _ q34 _ 113 rfl rfl) (Mist.Rule.bridge_s q5 q8 false q480 q563) :) :); have q841 := (fun (q636 : Tropic.Good Mist.kit false false (W y)) =>
       have q645 := (Tropic.Step.prod_sign _ q3 _ q6 rfl false _ (@And.left _ _ (@Mist.Abs.basic K _ v _)) (Tropic.Step.of_zero Mist.kit (W y) true q636) :); have q725 := (fun (q641 : ¬Tropic.Good Mist.kit false false q208) =>
       have q646 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q7 q6 q641) :); have q648 := (fun (q644 : ¬Tropic.Good Mist.kit true true q7) => Mist.Rule.bridge_np q8 q7 false (Tropic.Op.maxX Mist.kit q7 q6) q644
       (Mist.Rule.bridge_nn q8 q6 true q646 q645) :); have q651 := (fun (q643 : Tropic.Good Mist.kit false false q205) => have q649 := (Mist.Rule.bridge_nn q19 q7 true (Tropic.Step.of_zero Mist.kit q205 true q643)
       (Classical.byContradiction q648) :); (Mist.Rule.bridge_pn q19 q15 false q203 (Tropic.Step.pow_even Mist.kit r q15 2 rfl) q649 :) :); have q652 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q7 q17 q651) :);
       have q655 := (fun (q642 : Tropic.Good Mist.kit false false q16) => have q653 := (Tropic.Step.prod_sign _ _ _ q17 rfl _ _ (Tropic.Step.of_zero Mist.kit q16 true q642) (Classical.byContradiction q215) :);
       (Mist.Rule.bridge_pn q19 q15 false q203 (Tropic.Step.pow_even Mist.kit r q15 2 rfl) (Mist.Rule.bridge_nn q19 q17 true q652 q653) :) :); have q656 := (Tropic.Step.prod_nz Mist.kit q16 (W x) q17 rfl q655 q231 :);
       have q657 := (Tropic.Step.of_zero Mist.kit q18 false (Mist.Rule.log_mul _ _ _ rfl q656) :); have q658 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 49))) q235 (Tropic.Pack.spot (Nat.pow 113 29))
       (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q197 q657) :); have q659 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q161 _ q188) _ (Tropic.Lin.plus _ _ _ _ _ q196 _ q658) :); have q667 := (fun
       (q664 : Tropic.Good Mist.kit true true q22) => have q665 := (Tropic.Step.sign_zero _ _ q260 (@Iff.mp _ _ q253 q664) :); (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q655 q665 :) :); have q678 := (fun
       (q676 : ¬Tropic.Good Mist.kit true true q6) => Mist.Rule.bridge_np q8 q6 false (Tropic.Op.maxY Mist.kit q7 q6) q676 (Mist.Rule.bridge_nn q8 q6 true q646 q645) :); have q679 := (Tropic.Step.sign_zero _ _ q273
       (Classical.byContradiction q678) :); have q688 := (fun (q670 : ¬Tropic.Good Mist.kit true true q25) => have q675 := (fun (q673 : Tropic.Good Mist.kit false false q3) => have q674 := (Tropic.Step.prod_sign Mist.kit q12 q3 q25
       (@Eq.refl ℝ q25) false true (And.left (@Mist.Abs.basic K qi1 v c)) (Tropic.Step.of_zero Mist.kit q3 true q673) :); (q670 q674 :) :); have q681 := (fun (q672 : ¬Tropic.Good Mist.kit false false (W y)) =>
       Tropic.Step.prod_nz Mist.kit q3 (W y) q6 rfl q675 q672 q679 :); have q682 := (Tropic.Step.of_zero Mist.kit (W y) true (Classical.byContradiction q681) :); have q683 := (@Iff.mpr (Tropic.Good Mist.kit true true q13)
       (Tropic.Good Mist.kit true true (W y)) (Mist.Rule.eq_sign _ _ true (Step.weight step)) q682 :); have q685 := (fun (q671 : ¬Tropic.Good Mist.kit false false q12) => Tropic.Step.prod_nz Mist.kit q12 (W x) q13 rfl q671 q231
       (Tropic.Step.sign_zero _ _ q216 q683) :); have q686 := (Tropic.Step.prod_left Mist.kit q12 q3 q25 rfl (Classical.byContradiction q685) :); (q670 (Tropic.Step.of_zero Mist.kit q25 true q686) :) :); have q689 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q23) (Tropic.Good Mist.kit true true q25) q266 (Classical.byContradiction q688) :); have q695 := (Tropic.Step.sign_zero _ _ q295 (Classical.byContradiction q648) :); have q697 := (fun
       (q694 : ¬Tropic.Good Mist.kit false false q2) => Tropic.Step.prod_nz Mist.kit q2 (W x) q7 rfl q694 q231 q695 :); have q698 := (Tropic.Step.of_zero Mist.kit q2 true (Classical.byContradiction q697) :); have q700 := (fun
       (q668 : ¬Tropic.Good Mist.kit true true q20) => have q691 := (fun (q669 : q20 ≤ q23) => have q690 := (Mist.Rule.bridge_nn q20 q23 true (@Iff.mp _ _ (Tropic.Op.leSub Mist.kit q20 q23) q669) q689 :); (q668 q690 :) :);
       have q692 := (Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.sub K _ v _ _ qi2)) q691 :); have q693 := (@Iff.mp _ (Tropic.Good Mist.kit false false q292) (Tropic.Op.eqSub Mist.kit q2 q20) q692 :); (Mist.Rule.bridge_np q2 q20 false
       (Tropic.Step.of_zero Mist.kit q292 false q693) q668 q698 :) :); have q702 := (fun (q661 : ¬q22 ≤ q27) => have q662 := (Tropic.Op.orElim _ _ (@And.left _ _ (@And.right _ _ (@Mist.Ultra.sub K _ v _ _ qi2))) q661 :);
       have q663 := (@Iff.mp _ (Tropic.Good Mist.kit false false q256) (Tropic.Op.eqSub Mist.kit q20 q22) q662 :); (Mist.Rule.bridge_np q20 q22 false (Tropic.Step.of_zero Mist.kit q256 false q663) q667
       (Classical.byContradiction q700) :) :); have q703 := (@Iff.mp _ (Tropic.Good Mist.kit true true q304) (Tropic.Op.leSub Mist.kit q22 q27) (Classical.byContradiction q702) :); have q707 := (fun
       (q660 : Tropic.Good Mist.kit false false q27) => have q704 := (Mist.Rule.bridge_nn q22 q27 true q703 (Tropic.Step.of_zero Mist.kit q27 true q660) :); have q705 := (@Iff.mp (Tropic.Good Mist.kit true true q22)
       (Tropic.Good Mist.kit true true q24) q253 q704 :); (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q655 (Tropic.Step.sign_zero _ _ q260 q705) :) :); have q708 := (Tropic.Step.prod_nz Mist.kit q27 (W x) q28 rfl q707 q231 :);
       have q709 := (Tropic.Step.of_zero Mist.kit q29 true (Mist.Rule.log_mul _ _ _ rfl q708) :); have q710 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 33)) q250 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 52)))
       (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q251 q709) :); have q711 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q7 q17 q651) :); have q712 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q19)
       (Real.log q17)) true q711 :); have q713 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 31))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q72 q712) _ q710 :); have q716 := (fun
       (q714 : Tropic.Good Mist.kit true true q28) => Tropic.Step.prod_nz Mist.kit q27 (W x) q28 rfl q707 q231 (Tropic.Step.sign_zero _ _ q328 q714) :); have q717 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q150
       (Mist.Rule.bridge_lr q28 q31 false q331 q716) :); have q718 := (Tropic.Lin.plus _ _ _ _ _ q326 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 60))) q717 :); have q719 := (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q655 :);
       have q720 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q16)) (Real.log q24)) true (Mist.Rule.log_mul _ _ _ rfl q719) :);
       have q721 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q155 (Mist.Rule.bridge_lr q22 q27 false q703 q667) :); have q722 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 61))) q721 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 40))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q334 q720) :); have q723 := (Tropic.Lin.plus _ _ _ _ _ q713 _ (Tropic.Lin.plus _ _ _ _ _ q718 _ q722) :); (Tropic.Lin.finish Mist.kit q34 true q14 true
       (Tropic.Pack.spot (Nat.pow 113 24)) q65 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 113 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot
       (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 45)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 46)) (Tropic.Pack.spot (Nat.pow 113 47))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 45)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 48)) (Tropic.Pack.spot (Nat.pow 113 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 47))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 24)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 49)) (Tropic.Pack.spot (Nat.pow 113 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 113 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 27)) (Tropic.Pack.spot (Nat.pow 113 20)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 31)) (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.spot (Nat.pow 113 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32))))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 50)) (Tropic.Pack.spot (Nat.pow 113 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 51))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 52)) (Tropic.Pack.spot (Nat.pow 113 53))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 51))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 54)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 55))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 54))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 56)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 113 57)) (Tropic.Pack.spot (Nat.pow 113 58))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 56))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 113 59)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 58)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 60)) (Tropic.Pack.spot (Nat.pow 113 59)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 53)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 61)) (Tropic.Pack.spot (Nat.pow 113 50))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 35))))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 39))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 40)) (Tropic.Pack.spot (Nat.pow 113 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 39)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 35))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 41))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 55))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 46))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 48))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 49))) (Tropic.Pack.spot
       (Nat.pow 113 29))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 31))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 52)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 57)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 60)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 61)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 40))))))) (Tropic.Lin.plus _ _ _ _ _ q659 _ q723) 0 (@Tropic.checked _ q34 _ 113 rfl rfl) q346 :) :); have q726 := (Tropic.Step.of_zero Mist.kit q208 true
       (Classical.byContradiction q725) :); have q806 := (fun (q637 : Tropic.Good Mist.kit false false q2) => have q727 := (Tropic.Step.prod_sign _ _ _ q7 rfl _ _ (Tropic.Step.of_zero Mist.kit q2 true q637)
       (Classical.byContradiction q215) :); have q729 := (fun (q640 : ¬Tropic.Good Mist.kit true true q7) => Mist.Rule.bridge_np q8 q7 false (Tropic.Op.maxX Mist.kit q7 q6) q640 (Mist.Rule.bridge_nn q8 q7 true q726 q727) :);
       have q732 := (fun (q639 : Tropic.Good Mist.kit false false q205) => have q730 := (Mist.Rule.bridge_nn q19 q7 true (Tropic.Step.of_zero Mist.kit q205 true q639) (Classical.byContradiction q729) :);
       (Mist.Rule.bridge_pn q19 q15 false q203 (Tropic.Step.pow_even Mist.kit r q15 2 rfl) q730 :) :); have q733 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q7 q17 q732) :); have q736 := (fun
       (q638 : Tropic.Good Mist.kit false false q16) => have q734 := (Tropic.Step.prod_sign _ _ _ q17 rfl _ _ (Tropic.Step.of_zero Mist.kit q16 true q638) (Classical.byContradiction q215) :); (Mist.Rule.bridge_pn q19 q15 false q203
       (Tropic.Step.pow_even Mist.kit r q15 2 rfl) (Mist.Rule.bridge_nn q19 q17 true q733 q734) :) :); have q737 := (Tropic.Step.prod_nz Mist.kit q16 (W x) q17 rfl q736 q231 :); have q738 := (Tropic.Step.of_zero Mist.kit q18 false
       (Mist.Rule.log_mul _ _ _ rfl q737) :); have q739 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 49))) q235 (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q197 q738) :);
       have q740 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q161 _ q188) _ (Tropic.Lin.plus _ _ _ _ _ q196 _ q739) :); have q748 := (fun (q745 : Tropic.Good Mist.kit true true q22) =>
       have q746 := (Tropic.Step.sign_zero _ _ q260 (@Iff.mp _ _ q253 q745) :); (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q736 q746 :) :); have q759 := (fun (q757 : ¬Tropic.Good Mist.kit true true q6) =>
       Mist.Rule.bridge_np q8 q6 false (Tropic.Op.maxY Mist.kit q7 q6) q757 (Mist.Rule.bridge_nn q8 q7 true q726 q727) :); have q760 := (Tropic.Step.sign_zero _ _ q273 (Classical.byContradiction q759) :); have q769 := (fun
       (q751 : ¬Tropic.Good Mist.kit true true q25) => have q756 := (fun (q754 : Tropic.Good Mist.kit false false q3) => have q755 := (Tropic.Step.prod_sign Mist.kit q12 q3 q25 (@Eq.refl ℝ q25) false true (And.left
       (@Mist.Abs.basic K qi1 v c)) (Tropic.Step.of_zero Mist.kit q3 true q754) :); (q751 q755 :) :); have q762 := (fun (q753 : ¬Tropic.Good Mist.kit false false (W y)) => Tropic.Step.prod_nz Mist.kit q3 (W y) q6 rfl q756 q753 q760 :);
       have q763 := (Tropic.Step.of_zero Mist.kit (W y) true (Classical.byContradiction q762) :); have q764 := (@Iff.mpr (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true (W y)) (Mist.Rule.eq_sign _ _ true
       (Step.weight step)) q763 :); have q766 := (fun (q752 : ¬Tropic.Good Mist.kit false false q12) => Tropic.Step.prod_nz Mist.kit q12 (W x) q13 rfl q752 q231 (Tropic.Step.sign_zero _ _ q216 q764) :);
       have q767 := (Tropic.Step.prod_left Mist.kit q12 q3 q25 rfl (Classical.byContradiction q766) :); (q751 (Tropic.Step.of_zero Mist.kit q25 true q767) :) :); have q770 := (@Iff.mpr (Tropic.Good Mist.kit true true q23)
       (Tropic.Good Mist.kit true true q25) q266 (Classical.byContradiction q769) :); have q776 := (Tropic.Step.sign_zero _ _ q295 (Classical.byContradiction q729) :); have q778 := (fun (q775 : ¬Tropic.Good Mist.kit false false q2) =>
       Tropic.Step.prod_nz Mist.kit q2 (W x) q7 rfl q775 q231 q776 :); have q779 := (Tropic.Step.of_zero Mist.kit q2 true (Classical.byContradiction q778) :); have q781 := (fun (q749 : ¬Tropic.Good Mist.kit true true q20) =>
       have q772 := (fun (q750 : q20 ≤ q23) => have q771 := (Mist.Rule.bridge_nn q20 q23 true (@Iff.mp _ _ (Tropic.Op.leSub Mist.kit q20 q23) q750) q770 :); (q749 q771 :) :); have q773 := (Tropic.Op.orElim _ _ (@And.left _ _
       (@Mist.Ultra.sub K _ v _ _ qi2)) q772 :); have q774 := (@Iff.mp _ (Tropic.Good Mist.kit false false q292) (Tropic.Op.eqSub Mist.kit q2 q20) q773 :); (Mist.Rule.bridge_np q2 q20 false
       (Tropic.Step.of_zero Mist.kit q292 false q774) q749 q779 :) :); have q783 := (fun (q742 : ¬q22 ≤ q27) => have q743 := (Tropic.Op.orElim _ _ (@And.left _ _ (@And.right _ _ (@Mist.Ultra.sub K _ v _ _ qi2))) q742 :);
       have q744 := (@Iff.mp _ (Tropic.Good Mist.kit false false q256) (Tropic.Op.eqSub Mist.kit q20 q22) q743 :); (Mist.Rule.bridge_np q20 q22 false (Tropic.Step.of_zero Mist.kit q256 false q744) q748
       (Classical.byContradiction q781) :) :); have q784 := (@Iff.mp _ (Tropic.Good Mist.kit true true q304) (Tropic.Op.leSub Mist.kit q22 q27) (Classical.byContradiction q783) :); have q788 := (fun
       (q741 : Tropic.Good Mist.kit false false q27) => have q785 := (Mist.Rule.bridge_nn q22 q27 true q784 (Tropic.Step.of_zero Mist.kit q27 true q741) :); have q786 := (@Iff.mp (Tropic.Good Mist.kit true true q22)
       (Tropic.Good Mist.kit true true q24) q253 q785 :); (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q736 (Tropic.Step.sign_zero _ _ q260 q786) :) :); have q789 := (Tropic.Step.prod_nz Mist.kit q27 (W x) q28 rfl q788 q231 :);
       have q790 := (Tropic.Step.of_zero Mist.kit q29 true (Mist.Rule.log_mul _ _ _ rfl q789) :); have q791 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 33)) q250 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 52)))
       (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q251 q790) :); have q792 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q7 q17 q732) :); have q793 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q19)
       (Real.log q17)) true q792 :); have q794 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 31))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q72 q793) _ q791 :); have q797 := (fun
       (q795 : Tropic.Good Mist.kit true true q28) => Tropic.Step.prod_nz Mist.kit q27 (W x) q28 rfl q788 q231 (Tropic.Step.sign_zero _ _ q328 q795) :); have q798 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q150
       (Mist.Rule.bridge_lr q28 q31 false q331 q797) :); have q799 := (Tropic.Lin.plus _ _ _ _ _ q326 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 60))) q798 :); have q800 := (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q736 :);
       have q801 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q16)) (Real.log q24)) true (Mist.Rule.log_mul _ _ _ rfl q800) :);
       have q802 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q155 (Mist.Rule.bridge_lr q22 q27 false q784 q748) :); have q803 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 61))) q802 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 40))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q334 q801) :); have q804 := (Tropic.Lin.plus _ _ _ _ _ q794 _ (Tropic.Lin.plus _ _ _ _ _ q799 _ q803) :); (Tropic.Lin.finish Mist.kit q34 true q14 true
       (Tropic.Pack.spot (Nat.pow 113 24)) q65 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 113 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot
       (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 45)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 46)) (Tropic.Pack.spot (Nat.pow 113 47))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 45)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 48)) (Tropic.Pack.spot (Nat.pow 113 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 47))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 24)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 49)) (Tropic.Pack.spot (Nat.pow 113 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 113 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 27)) (Tropic.Pack.spot (Nat.pow 113 20)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 31)) (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.spot (Nat.pow 113 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32))))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 50)) (Tropic.Pack.spot (Nat.pow 113 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 51))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 52)) (Tropic.Pack.spot (Nat.pow 113 53))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 51))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 54)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 55))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 54))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 56)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 113 57)) (Tropic.Pack.spot (Nat.pow 113 58))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 56))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 113 59)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 58)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 60)) (Tropic.Pack.spot (Nat.pow 113 59)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 53)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 61)) (Tropic.Pack.spot (Nat.pow 113 50))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 35))))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 39))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 40)) (Tropic.Pack.spot (Nat.pow 113 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 39)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 35))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 41))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 55))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 46))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 48))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 49))) (Tropic.Pack.spot
       (Nat.pow 113 29))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 31))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 52)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 57)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 60)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 61)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 40))))))) (Tropic.Lin.plus _ _ _ _ _ q740 _ q804) 0 (@Tropic.checked _ q34 _ 113 rfl rfl) q346 :) :); have q807 := (Tropic.Step.prod_nz Mist.kit q2 (W x) q7 rfl q806 q231 :);
       have q808 := (Tropic.Step.of_zero Mist.kit q32 true (Mist.Rule.log_mul _ _ _ rfl q807) :); have q809 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 4)) q106 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 67)))
       (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q128 q808) :); have q810 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q127) _ q809 :); have q811 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q725) :);
       have q812 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q7)) false q811 :); have q813 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 62)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q112 q812)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 15))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q434 q436) :); have q814 := (Tropic.Lin.plus _ _ _ _ _ q810 _ (Tropic.Lin.plus _ _ _ _ _ q813 _ q445) :); have q830 := (fun
       (q816 : ¬Tropic.Good Mist.kit true true q25) => have q821 := (fun (q819 : Tropic.Good Mist.kit false false q3) => have q820 := (Tropic.Step.prod_sign Mist.kit q12 q3 q25 (@Eq.refl ℝ q25) false true (And.left
       (@Mist.Abs.basic K qi1 v c)) (Tropic.Step.of_zero Mist.kit q3 true q819) :); (q816 q820 :) :); have q823 := (fun (q818 : ¬Tropic.Good Mist.kit false false (W y)) => Tropic.Step.prod_nz Mist.kit q3 (W y) q6 rfl q821 q818
       (Tropic.Step.sign_zero _ _ q273 q645) :); have q824 := (Tropic.Step.of_zero Mist.kit (W y) true (Classical.byContradiction q823) :); have q825 := (@Iff.mpr (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true (W y))
       (Mist.Rule.eq_sign _ _ true (Step.weight step)) q824 :); have q827 := (fun (q817 : ¬Tropic.Good Mist.kit false false q12) => Tropic.Step.prod_nz Mist.kit q12 (W x) q13 rfl q817 q231 (Tropic.Step.sign_zero _ _ q216 q825) :);
       have q828 := (Tropic.Step.prod_left Mist.kit q12 q3 q25 rfl (Classical.byContradiction q827) :); (q816 (Tropic.Step.of_zero Mist.kit q25 true q828) :) :); have q831 := (@Iff.mpr (Tropic.Good Mist.kit true true q23)
       (Tropic.Good Mist.kit true true q25) q266 (Classical.byContradiction q830) :); have q834 := (fun (q815 : q20 ≤ q23) => have q832 := (Mist.Rule.bridge_nn q20 q23 true (@Iff.mp _ _ (Tropic.Op.leSub Mist.kit q20 q23) q815) q831 :);
       (Mist.Rule.bridge_np q20 q22 false (Tropic.Step.of_zero Mist.kit q256 false q606) q593 q832 :) :); have q835 := (Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.sub K _ v _ _ qi2)) q834 :); have q836 := (@Iff.mp _
       (Tropic.Good Mist.kit false false q292) (Tropic.Op.eqSub Mist.kit q2 q20) q835 :); have q837 := (Tropic.Step.of_zero Mist.kit q33 false (Mist.Rule.bridge_eq _ _ q836) :); have q838 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 113 68)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q120 q837) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 40))) (@Tropic.Lin.ofGood _ q34 _ q9 _ _ _ q334 q597) :); have q839 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q451 _ q574) _ (Tropic.Lin.plus _ _ _ _ _ q608 _ q838) :); (Tropic.Lin.finish Mist.kit q34 true q9 true (Tropic.Pack.spot (Nat.pow 113 13)) (Tropic.spot_intro Mist.kit q34 13 q9 113 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 0)) 1)
       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 0)) (Tropic.Pack.spot (Nat.pow 113 2))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 4)) (Tropic.Pack.spot (Nat.pow 113 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 3)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 65)) (Tropic.Pack.spot (Nat.pow 113 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 66))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 67)) (Tropic.Pack.spot (Nat.pow 113 63))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 66))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 62)) (Tropic.Pack.spot (Nat.pow 113 63))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 113 13)) (Tropic.Pack.spot (Nat.pow 113 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 2))
       (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 15)) (Tropic.Pack.spot (Nat.pow 113 16)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 17)) (Tropic.Pack.spot (Nat.pow 113 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 16))))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 24)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 25))))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 27)) (Tropic.Pack.spot (Nat.pow 113 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 31)) (Tropic.Pack.spot
       (Nat.pow 113 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.spot
       (Nat.pow 113 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 34)) (Tropic.Pack.spot (Nat.pow 113 35)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 36))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 68)) (Tropic.Pack.spot (Nat.pow 113 36))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 65))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 39)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 40)) (Tropic.Pack.spot (Nat.pow 113 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 39)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 113 35)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 41))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 67))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 113 62)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 17))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 25))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 24)) 3) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 31)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.spot (Nat.pow 113 34))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 68)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 40)))))))
       (Tropic.Lin.plus _ _ _ _ _ q814 _ q839) 0 (@Tropic.checked _ q34 _ 113 rfl rfl) (Mist.Rule.bridge_s q5 q8 false q480 q563) :) :); have q842 := (Tropic.Step.prod_nz Mist.kit q3 (W y) q6 rfl q635 q841 :);
       have q843 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log (W y))) (Real.log q6)) true (Mist.Rule.log_mul _ _ _ rfl q842) :); have q844 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
       (@Tropic.spot_intro _ q34 9 _ 113 rfl rfl) q843 :); have q1049 := (fun (q845 : Tropic.Good Mist.kit true true q6) => have q933 := (fun (q850 : ¬Tropic.Good Mist.kit false false q208) => have q854 := (Tropic.Step.of_zero _ _ true
       (Tropic.Op.maxComp Mist.kit q7 q6 q850) :); have q856 := (fun (q853 : ¬Tropic.Good Mist.kit true true q7) => Mist.Rule.bridge_np q8 q7 false (Tropic.Op.maxX Mist.kit q7 q6) q853 (Mist.Rule.bridge_nn q8 q6 true q854 q845) :);
       have q859 := (fun (q852 : Tropic.Good Mist.kit false false q205) => have q857 := (Mist.Rule.bridge_nn q19 q7 true (Tropic.Step.of_zero Mist.kit q205 true q852) (Classical.byContradiction q856) :);
       (Mist.Rule.bridge_pn q19 q15 false q203 (Tropic.Step.pow_even Mist.kit r q15 2 rfl) q857 :) :); have q860 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q7 q17 q859) :); have q863 := (fun
       (q851 : Tropic.Good Mist.kit false false q16) => have q861 := (Tropic.Step.prod_sign _ _ _ q17 rfl _ _ (Tropic.Step.of_zero Mist.kit q16 true q851) (Classical.byContradiction q215) :); (Mist.Rule.bridge_pn q19 q15 false q203
       (Tropic.Step.pow_even Mist.kit r q15 2 rfl) (Mist.Rule.bridge_nn q19 q17 true q860 q861) :) :); have q864 := (Tropic.Step.prod_nz Mist.kit q16 (W x) q17 rfl q863 q231 :); have q865 := (Tropic.Step.of_zero Mist.kit q18 false
       (Mist.Rule.log_mul _ _ _ rfl q864) :); have q866 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 49))) q235 (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q197 q865) :);
       have q867 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q161 _ q188) _ (Tropic.Lin.plus _ _ _ _ _ q196 _ q866) :); have q875 := (fun (q872 : Tropic.Good Mist.kit true true q22) =>
       have q873 := (Tropic.Step.sign_zero _ _ q260 (@Iff.mp _ _ q253 q872) :); (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q863 q873 :) :); have q886 := (fun (q884 : ¬Tropic.Good Mist.kit true true q6) =>
       Mist.Rule.bridge_np q8 q6 false (Tropic.Op.maxY Mist.kit q7 q6) q884 (Mist.Rule.bridge_nn q8 q6 true q854 q845) :); have q887 := (Tropic.Step.sign_zero _ _ q273 (Classical.byContradiction q886) :); have q896 := (fun
       (q878 : ¬Tropic.Good Mist.kit true true q25) => have q883 := (fun (q881 : Tropic.Good Mist.kit false false q3) => have q882 := (Tropic.Step.prod_sign Mist.kit q12 q3 q25 (@Eq.refl ℝ q25) false true (And.left
       (@Mist.Abs.basic K qi1 v c)) (Tropic.Step.of_zero Mist.kit q3 true q881) :); (q878 q882 :) :); have q889 := (fun (q880 : ¬Tropic.Good Mist.kit false false (W y)) => Tropic.Step.prod_nz Mist.kit q3 (W y) q6 rfl q883 q880 q887 :);
       have q890 := (Tropic.Step.of_zero Mist.kit (W y) true (Classical.byContradiction q889) :); have q891 := (@Iff.mpr (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true (W y)) (Mist.Rule.eq_sign _ _ true
       (Step.weight step)) q890 :); have q893 := (fun (q879 : ¬Tropic.Good Mist.kit false false q12) => Tropic.Step.prod_nz Mist.kit q12 (W x) q13 rfl q879 q231 (Tropic.Step.sign_zero _ _ q216 q891) :);
       have q894 := (Tropic.Step.prod_left Mist.kit q12 q3 q25 rfl (Classical.byContradiction q893) :); (q878 (Tropic.Step.of_zero Mist.kit q25 true q894) :) :); have q897 := (@Iff.mpr (Tropic.Good Mist.kit true true q23)
       (Tropic.Good Mist.kit true true q25) q266 (Classical.byContradiction q896) :); have q903 := (Tropic.Step.sign_zero _ _ q295 (Classical.byContradiction q856) :); have q905 := (fun (q902 : ¬Tropic.Good Mist.kit false false q2) =>
       Tropic.Step.prod_nz Mist.kit q2 (W x) q7 rfl q902 q231 q903 :); have q906 := (Tropic.Step.of_zero Mist.kit q2 true (Classical.byContradiction q905) :); have q908 := (fun (q876 : ¬Tropic.Good Mist.kit true true q20) =>
       have q899 := (fun (q877 : q20 ≤ q23) => have q898 := (Mist.Rule.bridge_nn q20 q23 true (@Iff.mp _ _ (Tropic.Op.leSub Mist.kit q20 q23) q877) q897 :); (q876 q898 :) :); have q900 := (Tropic.Op.orElim _ _ (@And.left _ _
       (@Mist.Ultra.sub K _ v _ _ qi2)) q899 :); have q901 := (@Iff.mp _ (Tropic.Good Mist.kit false false q292) (Tropic.Op.eqSub Mist.kit q2 q20) q900 :); (Mist.Rule.bridge_np q2 q20 false
       (Tropic.Step.of_zero Mist.kit q292 false q901) q876 q906 :) :); have q910 := (fun (q869 : ¬q22 ≤ q27) => have q870 := (Tropic.Op.orElim _ _ (@And.left _ _ (@And.right _ _ (@Mist.Ultra.sub K _ v _ _ qi2))) q869 :);
       have q871 := (@Iff.mp _ (Tropic.Good Mist.kit false false q256) (Tropic.Op.eqSub Mist.kit q20 q22) q870 :); (Mist.Rule.bridge_np q20 q22 false (Tropic.Step.of_zero Mist.kit q256 false q871) q875
       (Classical.byContradiction q908) :) :); have q911 := (@Iff.mp _ (Tropic.Good Mist.kit true true q304) (Tropic.Op.leSub Mist.kit q22 q27) (Classical.byContradiction q910) :); have q915 := (fun
       (q868 : Tropic.Good Mist.kit false false q27) => have q912 := (Mist.Rule.bridge_nn q22 q27 true q911 (Tropic.Step.of_zero Mist.kit q27 true q868) :); have q913 := (@Iff.mp (Tropic.Good Mist.kit true true q22)
       (Tropic.Good Mist.kit true true q24) q253 q912 :); (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q863 (Tropic.Step.sign_zero _ _ q260 q913) :) :); have q916 := (Tropic.Step.prod_nz Mist.kit q27 (W x) q28 rfl q915 q231 :);
       have q917 := (Tropic.Step.of_zero Mist.kit q29 true (Mist.Rule.log_mul _ _ _ rfl q916) :); have q918 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 33)) q250 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 52)))
       (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q251 q917) :); have q919 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q7 q17 q859) :); have q920 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q19)
       (Real.log q17)) true q919 :); have q921 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 31))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q72 q920) _ q918 :); have q924 := (fun
       (q922 : Tropic.Good Mist.kit true true q28) => Tropic.Step.prod_nz Mist.kit q27 (W x) q28 rfl q915 q231 (Tropic.Step.sign_zero _ _ q328 q922) :); have q925 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q150
       (Mist.Rule.bridge_lr q28 q31 false q331 q924) :); have q926 := (Tropic.Lin.plus _ _ _ _ _ q326 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 60))) q925 :); have q927 := (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q863 :);
       have q928 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q16)) (Real.log q24)) true (Mist.Rule.log_mul _ _ _ rfl q927) :);
       have q929 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q155 (Mist.Rule.bridge_lr q22 q27 false q911 q875) :); have q930 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 61))) q929 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 40))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q334 q928) :); have q931 := (Tropic.Lin.plus _ _ _ _ _ q921 _ (Tropic.Lin.plus _ _ _ _ _ q926 _ q930) :); (Tropic.Lin.finish Mist.kit q34 true q14 true
       (Tropic.Pack.spot (Nat.pow 113 24)) q65 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 113 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot
       (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 45)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 46)) (Tropic.Pack.spot (Nat.pow 113 47))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 45)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 48)) (Tropic.Pack.spot (Nat.pow 113 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 47))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 24)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 49)) (Tropic.Pack.spot (Nat.pow 113 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 113 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 27)) (Tropic.Pack.spot (Nat.pow 113 20)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 31)) (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.spot (Nat.pow 113 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32))))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 50)) (Tropic.Pack.spot (Nat.pow 113 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 51))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 52)) (Tropic.Pack.spot (Nat.pow 113 53))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 51))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 54)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 55))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 54))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 56)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 113 57)) (Tropic.Pack.spot (Nat.pow 113 58))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 56))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 113 59)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 58)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 60)) (Tropic.Pack.spot (Nat.pow 113 59)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 53)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 61)) (Tropic.Pack.spot (Nat.pow 113 50))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 35))))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 39))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 40)) (Tropic.Pack.spot (Nat.pow 113 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 39)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 35))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 41))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 55))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 46))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 48))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 49))) (Tropic.Pack.spot
       (Nat.pow 113 29))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 31))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 52)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 57)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 60)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 61)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 40))))))) (Tropic.Lin.plus _ _ _ _ _ q867 _ q931) 0 (@Tropic.checked _ q34 _ 113 rfl rfl) q346 :) :); have q934 := (Tropic.Step.of_zero Mist.kit q208 true
       (Classical.byContradiction q933) :); have q1014 := (fun (q846 : Tropic.Good Mist.kit false false q2) => have q935 := (Tropic.Step.prod_sign _ _ _ q7 rfl _ _ (Tropic.Step.of_zero Mist.kit q2 true q846)
       (Classical.byContradiction q215) :); have q937 := (fun (q849 : ¬Tropic.Good Mist.kit true true q7) => Mist.Rule.bridge_np q8 q7 false (Tropic.Op.maxX Mist.kit q7 q6) q849 (Mist.Rule.bridge_nn q8 q7 true q934 q935) :);
       have q940 := (fun (q848 : Tropic.Good Mist.kit false false q205) => have q938 := (Mist.Rule.bridge_nn q19 q7 true (Tropic.Step.of_zero Mist.kit q205 true q848) (Classical.byContradiction q937) :);
       (Mist.Rule.bridge_pn q19 q15 false q203 (Tropic.Step.pow_even Mist.kit r q15 2 rfl) q938 :) :); have q941 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q7 q17 q940) :); have q944 := (fun
       (q847 : Tropic.Good Mist.kit false false q16) => have q942 := (Tropic.Step.prod_sign _ _ _ q17 rfl _ _ (Tropic.Step.of_zero Mist.kit q16 true q847) (Classical.byContradiction q215) :); (Mist.Rule.bridge_pn q19 q15 false q203
       (Tropic.Step.pow_even Mist.kit r q15 2 rfl) (Mist.Rule.bridge_nn q19 q17 true q941 q942) :) :); have q945 := (Tropic.Step.prod_nz Mist.kit q16 (W x) q17 rfl q944 q231 :); have q946 := (Tropic.Step.of_zero Mist.kit q18 false
       (Mist.Rule.log_mul _ _ _ rfl q945) :); have q947 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 49))) q235 (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q197 q946) :);
       have q948 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q161 _ q188) _ (Tropic.Lin.plus _ _ _ _ _ q196 _ q947) :); have q956 := (fun (q953 : Tropic.Good Mist.kit true true q22) =>
       have q954 := (Tropic.Step.sign_zero _ _ q260 (@Iff.mp _ _ q253 q953) :); (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q944 q954 :) :); have q967 := (fun (q965 : ¬Tropic.Good Mist.kit true true q6) =>
       Mist.Rule.bridge_np q8 q6 false (Tropic.Op.maxY Mist.kit q7 q6) q965 (Mist.Rule.bridge_nn q8 q7 true q934 q935) :); have q968 := (Tropic.Step.sign_zero _ _ q273 (Classical.byContradiction q967) :); have q977 := (fun
       (q959 : ¬Tropic.Good Mist.kit true true q25) => have q964 := (fun (q962 : Tropic.Good Mist.kit false false q3) => have q963 := (Tropic.Step.prod_sign Mist.kit q12 q3 q25 (@Eq.refl ℝ q25) false true (And.left
       (@Mist.Abs.basic K qi1 v c)) (Tropic.Step.of_zero Mist.kit q3 true q962) :); (q959 q963 :) :); have q970 := (fun (q961 : ¬Tropic.Good Mist.kit false false (W y)) => Tropic.Step.prod_nz Mist.kit q3 (W y) q6 rfl q964 q961 q968 :);
       have q971 := (Tropic.Step.of_zero Mist.kit (W y) true (Classical.byContradiction q970) :); have q972 := (@Iff.mpr (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true (W y)) (Mist.Rule.eq_sign _ _ true
       (Step.weight step)) q971 :); have q974 := (fun (q960 : ¬Tropic.Good Mist.kit false false q12) => Tropic.Step.prod_nz Mist.kit q12 (W x) q13 rfl q960 q231 (Tropic.Step.sign_zero _ _ q216 q972) :);
       have q975 := (Tropic.Step.prod_left Mist.kit q12 q3 q25 rfl (Classical.byContradiction q974) :); (q959 (Tropic.Step.of_zero Mist.kit q25 true q975) :) :); have q978 := (@Iff.mpr (Tropic.Good Mist.kit true true q23)
       (Tropic.Good Mist.kit true true q25) q266 (Classical.byContradiction q977) :); have q984 := (Tropic.Step.sign_zero _ _ q295 (Classical.byContradiction q937) :); have q986 := (fun (q983 : ¬Tropic.Good Mist.kit false false q2) =>
       Tropic.Step.prod_nz Mist.kit q2 (W x) q7 rfl q983 q231 q984 :); have q987 := (Tropic.Step.of_zero Mist.kit q2 true (Classical.byContradiction q986) :); have q989 := (fun (q957 : ¬Tropic.Good Mist.kit true true q20) =>
       have q980 := (fun (q958 : q20 ≤ q23) => have q979 := (Mist.Rule.bridge_nn q20 q23 true (@Iff.mp _ _ (Tropic.Op.leSub Mist.kit q20 q23) q958) q978 :); (q957 q979 :) :); have q981 := (Tropic.Op.orElim _ _ (@And.left _ _
       (@Mist.Ultra.sub K _ v _ _ qi2)) q980 :); have q982 := (@Iff.mp _ (Tropic.Good Mist.kit false false q292) (Tropic.Op.eqSub Mist.kit q2 q20) q981 :); (Mist.Rule.bridge_np q2 q20 false
       (Tropic.Step.of_zero Mist.kit q292 false q982) q957 q987 :) :); have q991 := (fun (q950 : ¬q22 ≤ q27) => have q951 := (Tropic.Op.orElim _ _ (@And.left _ _ (@And.right _ _ (@Mist.Ultra.sub K _ v _ _ qi2))) q950 :);
       have q952 := (@Iff.mp _ (Tropic.Good Mist.kit false false q256) (Tropic.Op.eqSub Mist.kit q20 q22) q951 :); (Mist.Rule.bridge_np q20 q22 false (Tropic.Step.of_zero Mist.kit q256 false q952) q956
       (Classical.byContradiction q989) :) :); have q992 := (@Iff.mp _ (Tropic.Good Mist.kit true true q304) (Tropic.Op.leSub Mist.kit q22 q27) (Classical.byContradiction q991) :); have q996 := (fun
       (q949 : Tropic.Good Mist.kit false false q27) => have q993 := (Mist.Rule.bridge_nn q22 q27 true q992 (Tropic.Step.of_zero Mist.kit q27 true q949) :); have q994 := (@Iff.mp (Tropic.Good Mist.kit true true q22)
       (Tropic.Good Mist.kit true true q24) q253 q993 :); (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q944 (Tropic.Step.sign_zero _ _ q260 q994) :) :); have q997 := (Tropic.Step.prod_nz Mist.kit q27 (W x) q28 rfl q996 q231 :);
       have q998 := (Tropic.Step.of_zero Mist.kit q29 true (Mist.Rule.log_mul _ _ _ rfl q997) :); have q999 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 33)) q250 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 52)))
       (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q251 q998) :); have q1000 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q7 q17 q940) :); have q1001 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q19)
       (Real.log q17)) true q1000 :); have q1002 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 31))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q72 q1001) _ q999 :); have q1005 := (fun
       (q1003 : Tropic.Good Mist.kit true true q28) => Tropic.Step.prod_nz Mist.kit q27 (W x) q28 rfl q996 q231 (Tropic.Step.sign_zero _ _ q328 q1003) :); have q1006 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q150
       (Mist.Rule.bridge_lr q28 q31 false q331 q1005) :); have q1007 := (Tropic.Lin.plus _ _ _ _ _ q326 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 60))) q1006 :);
       have q1008 := (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q944 :); have q1009 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q16)) (Real.log q24)) true
       (Mist.Rule.log_mul _ _ _ rfl q1008) :); have q1010 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q155 (Mist.Rule.bridge_lr q22 q27 false q992 q956) :); have q1011 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 61))) q1010 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 40))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q334 q1009) :); have q1012 := (Tropic.Lin.plus _ _ _ _ _ q1002 _ (Tropic.Lin.plus _ _ _ _ _ q1007 _ q1011) :);
       (Tropic.Lin.finish Mist.kit q34 true q14 true (Tropic.Pack.spot (Nat.pow 113 24)) q65 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 45)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 46)) (Tropic.Pack.spot
       (Nat.pow 113 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 45)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 48)) (Tropic.Pack.spot (Nat.pow 113 2))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 47)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 24)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25))))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 49)) (Tropic.Pack.spot (Nat.pow 113 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 2)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 27))
       (Tropic.Pack.spot (Nat.pow 113 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Pack.spot
       (Nat.pow 113 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 31)) (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 32)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.spot (Nat.pow 113 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32)))))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 50)) (Tropic.Pack.spot (Nat.pow 113 20))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 51))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 52)) (Tropic.Pack.spot (Nat.pow 113 53))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 51))))) (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 54)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 55))))) 2) (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 54))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 56)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 57)) (Tropic.Pack.spot (Nat.pow 113 58))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 56))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 59)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 58)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 60))
       (Tropic.Pack.spot (Nat.pow 113 59))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 53)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 61)) (Tropic.Pack.spot (Nat.pow 113 50))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 35)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 27))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 39))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 40)) (Tropic.Pack.spot (Nat.pow 113 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 39)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 113 35)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 41))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 55))) 2) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 46))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 48))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 49))) (Tropic.Pack.spot (Nat.pow 113 29))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 31))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 52))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 57)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 60)))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 61))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 40))))))) (Tropic.Lin.plus _ _ _ _ _ q948 _ q1012) 0 (@Tropic.checked _ q34 _ 113 rfl rfl) q346 :) :);
       have q1015 := (Tropic.Step.prod_nz Mist.kit q2 (W x) q7 rfl q1014 q231 :); have q1016 := (Tropic.Step.of_zero Mist.kit q32 true (Mist.Rule.log_mul _ _ _ rfl q1015) :); have q1017 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 113 4)) q106 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 67))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q128 q1016) :); have q1018 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q127) _ q1017 :);
       have q1019 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q933) :); have q1020 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q7)) false q1019 :); have q1021 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 113 62)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q112 q1020) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 15))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q434 q436) :);
       have q1022 := (Tropic.Lin.plus _ _ _ _ _ q1018 _ (Tropic.Lin.plus _ _ _ _ _ q1021 _ q445) :); have q1038 := (fun (q1024 : ¬Tropic.Good Mist.kit true true q25) => have q1029 := (fun (q1027 : Tropic.Good Mist.kit false false q3) =>
       have q1028 := (Tropic.Step.prod_sign Mist.kit q12 q3 q25 (@Eq.refl ℝ q25) false true (And.left (@Mist.Abs.basic K qi1 v c)) (Tropic.Step.of_zero Mist.kit q3 true q1027) :); (q1024 q1028 :) :); have q1031 := (fun
       (q1026 : ¬Tropic.Good Mist.kit false false (W y)) => Tropic.Step.prod_nz Mist.kit q3 (W y) q6 rfl q1029 q1026 (Tropic.Step.sign_zero _ _ q273 q845) :); have q1032 := (Tropic.Step.of_zero Mist.kit (W y) true
       (Classical.byContradiction q1031) :); have q1033 := (@Iff.mpr (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true (W y)) (Mist.Rule.eq_sign _ _ true (Step.weight step)) q1032 :); have q1035 := (fun
       (q1025 : ¬Tropic.Good Mist.kit false false q12) => Tropic.Step.prod_nz Mist.kit q12 (W x) q13 rfl q1025 q231 (Tropic.Step.sign_zero _ _ q216 q1033) :); have q1036 := (Tropic.Step.prod_left Mist.kit q12 q3 q25 rfl
       (Classical.byContradiction q1035) :); (q1024 (Tropic.Step.of_zero Mist.kit q25 true q1036) :) :); have q1039 := (@Iff.mpr (Tropic.Good Mist.kit true true q23) (Tropic.Good Mist.kit true true q25) q266
       (Classical.byContradiction q1038) :); have q1042 := (fun (q1023 : q20 ≤ q23) => have q1040 := (Mist.Rule.bridge_nn q20 q23 true (@Iff.mp _ _ (Tropic.Op.leSub Mist.kit q20 q23) q1023) q1039 :); (Mist.Rule.bridge_np q20 q22 false
       (Tropic.Step.of_zero Mist.kit q256 false q606) q593 q1040 :) :); have q1043 := (Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.sub K _ v _ _ qi2)) q1042 :); have q1044 := (@Iff.mp _ (Tropic.Good Mist.kit false false q292)
       (Tropic.Op.eqSub Mist.kit q2 q20) q1043 :); have q1045 := (Tropic.Step.of_zero Mist.kit q33 false (Mist.Rule.bridge_eq _ _ q1044) :); have q1046 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 68))
       (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q120 q1045) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 40))) (@Tropic.Lin.ofGood _ q34 _ q9 _ _ _ q334 q597) :); have q1047 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q451 _ q574) _ (Tropic.Lin.plus _ _ _ _ _ q608 _ q1046) :); (Tropic.Lin.finish Mist.kit q34 true q9 true (Tropic.Pack.spot (Nat.pow 113 13)) (Tropic.spot_intro Mist.kit q34 13 q9 113 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 0)) 1)
       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 0)) (Tropic.Pack.spot (Nat.pow 113 2))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 4)) (Tropic.Pack.spot (Nat.pow 113 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 3)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 65)) (Tropic.Pack.spot (Nat.pow 113 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 66))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 67)) (Tropic.Pack.spot (Nat.pow 113 63))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 66))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 62)) (Tropic.Pack.spot (Nat.pow 113 63))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 113 13)) (Tropic.Pack.spot (Nat.pow 113 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 2))
       (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 15)) (Tropic.Pack.spot (Nat.pow 113 16)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 17)) (Tropic.Pack.spot (Nat.pow 113 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 16))))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 24)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 25))))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 27)) (Tropic.Pack.spot (Nat.pow 113 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 31)) (Tropic.Pack.spot
       (Nat.pow 113 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.spot
       (Nat.pow 113 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 34)) (Tropic.Pack.spot (Nat.pow 113 35)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 36))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 68)) (Tropic.Pack.spot (Nat.pow 113 36))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 65))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 39)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 40)) (Tropic.Pack.spot (Nat.pow 113 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 39)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 113 35)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 41))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 67))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 113 62)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 17))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 25))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 24)) 3) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 31)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.spot (Nat.pow 113 34))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 68)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 40)))))))
       (Tropic.Lin.plus _ _ _ _ _ q1022 _ q1047) 0 (@Tropic.checked _ q34 _ 113 rfl rfl) (Mist.Rule.bridge_s q5 q8 false q480 q563) :) :); have q1050 := (Mist.Rule.bridge_l q8 q6 false (Tropic.Op.maxY Mist.kit q7 q6) q1049 :);
       have q1051 := (Tropic.Lin.ofGood _ _ true q9 false _ _ q43 q1050 :); have q1052 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 9))) q844 (Tropic.Pack.spot (Nat.pow 113 11)) q1051 :); have q1261 := (fun
       (q1054 : Tropic.Good Mist.kit false false q12) => have q1063 := (Tropic.Step.prod_sign _ _ _ q13 rfl _ _ (Tropic.Step.of_zero Mist.kit q12 true q1054) (Classical.byContradiction q215) :); have q1064 := (@Iff.mp
       (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true (W y)) (Mist.Rule.eq_sign _ _ true (Step.weight step)) q1063 :); have q1065 := (Tropic.Step.prod_sign Mist.kit q3 (W y) q6 (@Eq.refl ℝ q6) false true (And.left
       (@Mist.Abs.basic K qi1 v (f j y))) q1064 :); have q1145 := (fun (q1059 : ¬Tropic.Good Mist.kit false false q208) => have q1066 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q7 q6 q1059) :); have q1068 := (fun
       (q1062 : ¬Tropic.Good Mist.kit true true q7) => Mist.Rule.bridge_np q8 q7 false (Tropic.Op.maxX Mist.kit q7 q6) q1062 (Mist.Rule.bridge_nn q8 q6 true q1066 q1065) :); have q1071 := (fun
       (q1061 : Tropic.Good Mist.kit false false q205) => have q1069 := (Mist.Rule.bridge_nn q19 q7 true (Tropic.Step.of_zero Mist.kit q205 true q1061) (Classical.byContradiction q1068) :); (Mist.Rule.bridge_pn q19 q15 false q203
       (Tropic.Step.pow_even Mist.kit r q15 2 rfl) q1069 :) :); have q1072 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q7 q17 q1071) :); have q1075 := (fun (q1060 : Tropic.Good Mist.kit false false q16) =>
       have q1073 := (Tropic.Step.prod_sign _ _ _ q17 rfl _ _ (Tropic.Step.of_zero Mist.kit q16 true q1060) (Classical.byContradiction q215) :); (Mist.Rule.bridge_pn q19 q15 false q203 (Tropic.Step.pow_even Mist.kit r q15 2 rfl)
       (Mist.Rule.bridge_nn q19 q17 true q1072 q1073) :) :); have q1076 := (Tropic.Step.prod_nz Mist.kit q16 (W x) q17 rfl q1075 q231 :); have q1077 := (Tropic.Step.of_zero Mist.kit q18 false (Mist.Rule.log_mul _ _ _ rfl q1076) :);
       have q1078 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 49))) q235 (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q197 q1077) :); have q1079 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q161 _ q188) _ (Tropic.Lin.plus _ _ _ _ _ q196 _ q1078) :); have q1087 := (fun (q1084 : Tropic.Good Mist.kit true true q22) => have q1085 := (Tropic.Step.sign_zero _ _ q260 (@Iff.mp _ _ q253 q1084) :);
       (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q1075 q1085 :) :); have q1098 := (fun (q1096 : ¬Tropic.Good Mist.kit true true q6) => Mist.Rule.bridge_np q8 q6 false (Tropic.Op.maxY Mist.kit q7 q6) q1096
       (Mist.Rule.bridge_nn q8 q6 true q1066 q1065) :); have q1099 := (Tropic.Step.sign_zero _ _ q273 (Classical.byContradiction q1098) :); have q1108 := (fun (q1090 : ¬Tropic.Good Mist.kit true true q25) => have q1095 := (fun
       (q1093 : Tropic.Good Mist.kit false false q3) => have q1094 := (Tropic.Step.prod_sign Mist.kit q12 q3 q25 (@Eq.refl ℝ q25) false true (And.left (@Mist.Abs.basic K qi1 v c)) (Tropic.Step.of_zero Mist.kit q3 true q1093) :);
       (q1090 q1094 :) :); have q1101 := (fun (q1092 : ¬Tropic.Good Mist.kit false false (W y)) => Tropic.Step.prod_nz Mist.kit q3 (W y) q6 rfl q1095 q1092 q1099 :); have q1102 := (Tropic.Step.of_zero Mist.kit (W y) true
       (Classical.byContradiction q1101) :); have q1103 := (@Iff.mpr (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true (W y)) (Mist.Rule.eq_sign _ _ true (Step.weight step)) q1102 :); have q1105 := (fun
       (q1091 : ¬Tropic.Good Mist.kit false false q12) => Tropic.Step.prod_nz Mist.kit q12 (W x) q13 rfl q1091 q231 (Tropic.Step.sign_zero _ _ q216 q1103) :); have q1106 := (Tropic.Step.prod_left Mist.kit q12 q3 q25 rfl
       (Classical.byContradiction q1105) :); (q1090 (Tropic.Step.of_zero Mist.kit q25 true q1106) :) :); have q1109 := (@Iff.mpr (Tropic.Good Mist.kit true true q23) (Tropic.Good Mist.kit true true q25) q266
       (Classical.byContradiction q1108) :); have q1115 := (Tropic.Step.sign_zero _ _ q295 (Classical.byContradiction q1068) :); have q1117 := (fun (q1114 : ¬Tropic.Good Mist.kit false false q2) => Tropic.Step.prod_nz Mist.kit q2
       (W x) q7 rfl q1114 q231 q1115 :); have q1118 := (Tropic.Step.of_zero Mist.kit q2 true (Classical.byContradiction q1117) :); have q1120 := (fun (q1088 : ¬Tropic.Good Mist.kit true true q20) => have q1111 := (fun (q1089 : q20 ≤ q23) =>
       have q1110 := (Mist.Rule.bridge_nn q20 q23 true (@Iff.mp _ _ (Tropic.Op.leSub Mist.kit q20 q23) q1089) q1109 :); (q1088 q1110 :) :); have q1112 := (Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.sub K _ v _ _ qi2)) q1111 :);
       have q1113 := (@Iff.mp _ (Tropic.Good Mist.kit false false q292) (Tropic.Op.eqSub Mist.kit q2 q20) q1112 :); (Mist.Rule.bridge_np q2 q20 false (Tropic.Step.of_zero Mist.kit q292 false q1113) q1088 q1118 :) :); have q1122 := (fun
       (q1081 : ¬q22 ≤ q27) => have q1082 := (Tropic.Op.orElim _ _ (@And.left _ _ (@And.right _ _ (@Mist.Ultra.sub K _ v _ _ qi2))) q1081 :); have q1083 := (@Iff.mp _ (Tropic.Good Mist.kit false false q256)
       (Tropic.Op.eqSub Mist.kit q20 q22) q1082 :); (Mist.Rule.bridge_np q20 q22 false (Tropic.Step.of_zero Mist.kit q256 false q1083) q1087 (Classical.byContradiction q1120) :) :); have q1123 := (@Iff.mp _
       (Tropic.Good Mist.kit true true q304) (Tropic.Op.leSub Mist.kit q22 q27) (Classical.byContradiction q1122) :); have q1127 := (fun (q1080 : Tropic.Good Mist.kit false false q27) => have q1124 := (Mist.Rule.bridge_nn q22 q27 true q1123
       (Tropic.Step.of_zero Mist.kit q27 true q1080) :); have q1125 := (@Iff.mp (Tropic.Good Mist.kit true true q22) (Tropic.Good Mist.kit true true q24) q253 q1124 :); (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q1075
       (Tropic.Step.sign_zero _ _ q260 q1125) :) :); have q1128 := (Tropic.Step.prod_nz Mist.kit q27 (W x) q28 rfl q1127 q231 :); have q1129 := (Tropic.Step.of_zero Mist.kit q29 true (Mist.Rule.log_mul _ _ _ rfl q1128) :);
       have q1130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 33)) q250 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 52))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q251 q1129) :); have q1131 := (Mist.Rule.bridge_eq _ _
       (Tropic.Op.maxComp Mist.kit q7 q17 q1071) :); have q1132 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q19) (Real.log q17)) true q1131 :); have q1133 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 31))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q72 q1132) _ q1130 :); have q1136 := (fun (q1134 : Tropic.Good Mist.kit true true q28) => Tropic.Step.prod_nz Mist.kit q27 (W x) q28 rfl q1127 q231
       (Tropic.Step.sign_zero _ _ q328 q1134) :); have q1137 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q150 (Mist.Rule.bridge_lr q28 q31 false q331 q1136) :); have q1138 := (Tropic.Lin.plus _ _ _ _ _ q326 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 60))) q1137 :); have q1139 := (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q1075 :); have q1140 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11)
       (Real.log q16)) (Real.log q24)) true (Mist.Rule.log_mul _ _ _ rfl q1139) :); have q1141 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q155 (Mist.Rule.bridge_lr q22 q27 false q1123 q1087) :); have q1142 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 61))) q1141 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 40))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q334 q1140) :); have q1143 := (Tropic.Lin.plus _ _ _ _ _ q1133 _
       (Tropic.Lin.plus _ _ _ _ _ q1138 _ q1142) :); (Tropic.Lin.finish Mist.kit q34 true q14 true (Tropic.Pack.spot (Nat.pow 113 24)) q65 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 8)))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 45)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 113 46)) (Tropic.Pack.spot (Nat.pow 113 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 45)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 48))
       (Tropic.Pack.spot (Nat.pow 113 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 47)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 24)) (Tropic.Pack.spot (Nat.pow 113 1)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 49)) (Tropic.Pack.spot (Nat.pow 113 0))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 4))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 27)) (Tropic.Pack.spot (Nat.pow 113 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 31))
       (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.spot (Nat.pow 113 26)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 50)) (Tropic.Pack.spot
       (Nat.pow 113 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 51))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 52)) (Tropic.Pack.spot (Nat.pow 113 53))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 51))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 54)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 55))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 54))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 56)))) 2)
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 57)) (Tropic.Pack.spot (Nat.pow 113 58))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 56))))) 2)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 59)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 58)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 60)) (Tropic.Pack.spot (Nat.pow 113 59))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 53)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 61))
       (Tropic.Pack.spot (Nat.pow 113 50))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 35)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot
       (Nat.pow 113 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 39))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 40)) (Tropic.Pack.spot (Nat.pow 113 41))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 39)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 35)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 41))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 55))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 46))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 48))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 49))) (Tropic.Pack.spot (Nat.pow 113 29))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 31))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 52))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 57)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 60)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 61))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 40))))))) (Tropic.Lin.plus _ _ _ _ _ q1079 _ q1143) 0
       (@Tropic.checked _ q34 _ 113 rfl rfl) q346 :) :); have q1146 := (Tropic.Step.of_zero Mist.kit q208 true (Classical.byContradiction q1145) :); have q1226 := (fun (q1055 : Tropic.Good Mist.kit false false q2) =>
       have q1147 := (Tropic.Step.prod_sign _ _ _ q7 rfl _ _ (Tropic.Step.of_zero Mist.kit q2 true q1055) (Classical.byContradiction q215) :); have q1149 := (fun (q1058 : ¬Tropic.Good Mist.kit true true q7) =>
       Mist.Rule.bridge_np q8 q7 false (Tropic.Op.maxX Mist.kit q7 q6) q1058 (Mist.Rule.bridge_nn q8 q7 true q1146 q1147) :); have q1152 := (fun (q1057 : Tropic.Good Mist.kit false false q205) =>
       have q1150 := (Mist.Rule.bridge_nn q19 q7 true (Tropic.Step.of_zero Mist.kit q205 true q1057) (Classical.byContradiction q1149) :); (Mist.Rule.bridge_pn q19 q15 false q203 (Tropic.Step.pow_even Mist.kit r q15 2 rfl) q1150 :) :);
       have q1153 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q7 q17 q1152) :); have q1156 := (fun (q1056 : Tropic.Good Mist.kit false false q16) => have q1154 := (Tropic.Step.prod_sign _ _ _ q17 rfl _ _
       (Tropic.Step.of_zero Mist.kit q16 true q1056) (Classical.byContradiction q215) :); (Mist.Rule.bridge_pn q19 q15 false q203 (Tropic.Step.pow_even Mist.kit r q15 2 rfl) (Mist.Rule.bridge_nn q19 q17 true q1153 q1154) :) :);
       have q1157 := (Tropic.Step.prod_nz Mist.kit q16 (W x) q17 rfl q1156 q231 :); have q1158 := (Tropic.Step.of_zero Mist.kit q18 false (Mist.Rule.log_mul _ _ _ rfl q1157) :); have q1159 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 49))) q235 (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q197 q1158) :); have q1160 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q161 _ q188) _
       (Tropic.Lin.plus _ _ _ _ _ q196 _ q1159) :); have q1168 := (fun (q1165 : Tropic.Good Mist.kit true true q22) => have q1166 := (Tropic.Step.sign_zero _ _ q260 (@Iff.mp _ _ q253 q1165) :);
       (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q1156 q1166 :) :); have q1179 := (fun (q1177 : ¬Tropic.Good Mist.kit true true q6) => Mist.Rule.bridge_np q8 q6 false (Tropic.Op.maxY Mist.kit q7 q6) q1177
       (Mist.Rule.bridge_nn q8 q7 true q1146 q1147) :); have q1180 := (Tropic.Step.sign_zero _ _ q273 (Classical.byContradiction q1179) :); have q1189 := (fun (q1171 : ¬Tropic.Good Mist.kit true true q25) => have q1176 := (fun
       (q1174 : Tropic.Good Mist.kit false false q3) => have q1175 := (Tropic.Step.prod_sign Mist.kit q12 q3 q25 (@Eq.refl ℝ q25) false true (And.left (@Mist.Abs.basic K qi1 v c)) (Tropic.Step.of_zero Mist.kit q3 true q1174) :);
       (q1171 q1175 :) :); have q1182 := (fun (q1173 : ¬Tropic.Good Mist.kit false false (W y)) => Tropic.Step.prod_nz Mist.kit q3 (W y) q6 rfl q1176 q1173 q1180 :); have q1183 := (Tropic.Step.of_zero Mist.kit (W y) true
       (Classical.byContradiction q1182) :); have q1184 := (@Iff.mpr (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true (W y)) (Mist.Rule.eq_sign _ _ true (Step.weight step)) q1183 :); have q1186 := (fun
       (q1172 : ¬Tropic.Good Mist.kit false false q12) => Tropic.Step.prod_nz Mist.kit q12 (W x) q13 rfl q1172 q231 (Tropic.Step.sign_zero _ _ q216 q1184) :); have q1187 := (Tropic.Step.prod_left Mist.kit q12 q3 q25 rfl
       (Classical.byContradiction q1186) :); (q1171 (Tropic.Step.of_zero Mist.kit q25 true q1187) :) :); have q1190 := (@Iff.mpr (Tropic.Good Mist.kit true true q23) (Tropic.Good Mist.kit true true q25) q266
       (Classical.byContradiction q1189) :); have q1196 := (Tropic.Step.sign_zero _ _ q295 (Classical.byContradiction q1149) :); have q1198 := (fun (q1195 : ¬Tropic.Good Mist.kit false false q2) => Tropic.Step.prod_nz Mist.kit q2
       (W x) q7 rfl q1195 q231 q1196 :); have q1199 := (Tropic.Step.of_zero Mist.kit q2 true (Classical.byContradiction q1198) :); have q1201 := (fun (q1169 : ¬Tropic.Good Mist.kit true true q20) => have q1192 := (fun (q1170 : q20 ≤ q23) =>
       have q1191 := (Mist.Rule.bridge_nn q20 q23 true (@Iff.mp _ _ (Tropic.Op.leSub Mist.kit q20 q23) q1170) q1190 :); (q1169 q1191 :) :); have q1193 := (Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.sub K _ v _ _ qi2)) q1192 :);
       have q1194 := (@Iff.mp _ (Tropic.Good Mist.kit false false q292) (Tropic.Op.eqSub Mist.kit q2 q20) q1193 :); (Mist.Rule.bridge_np q2 q20 false (Tropic.Step.of_zero Mist.kit q292 false q1194) q1169 q1199 :) :); have q1203 := (fun
       (q1162 : ¬q22 ≤ q27) => have q1163 := (Tropic.Op.orElim _ _ (@And.left _ _ (@And.right _ _ (@Mist.Ultra.sub K _ v _ _ qi2))) q1162 :); have q1164 := (@Iff.mp _ (Tropic.Good Mist.kit false false q256)
       (Tropic.Op.eqSub Mist.kit q20 q22) q1163 :); (Mist.Rule.bridge_np q20 q22 false (Tropic.Step.of_zero Mist.kit q256 false q1164) q1168 (Classical.byContradiction q1201) :) :); have q1204 := (@Iff.mp _
       (Tropic.Good Mist.kit true true q304) (Tropic.Op.leSub Mist.kit q22 q27) (Classical.byContradiction q1203) :); have q1208 := (fun (q1161 : Tropic.Good Mist.kit false false q27) => have q1205 := (Mist.Rule.bridge_nn q22 q27 true q1204
       (Tropic.Step.of_zero Mist.kit q27 true q1161) :); have q1206 := (@Iff.mp (Tropic.Good Mist.kit true true q22) (Tropic.Good Mist.kit true true q24) q253 q1205 :); (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q1156
       (Tropic.Step.sign_zero _ _ q260 q1206) :) :); have q1209 := (Tropic.Step.prod_nz Mist.kit q27 (W x) q28 rfl q1208 q231 :); have q1210 := (Tropic.Step.of_zero Mist.kit q29 true (Mist.Rule.log_mul _ _ _ rfl q1209) :);
       have q1211 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 33)) q250 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 52))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q251 q1210) :); have q1212 := (Mist.Rule.bridge_eq _ _
       (Tropic.Op.maxComp Mist.kit q7 q17 q1152) :); have q1213 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q19) (Real.log q17)) true q1212 :); have q1214 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 31))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q72 q1213) _ q1211 :); have q1217 := (fun (q1215 : Tropic.Good Mist.kit true true q28) => Tropic.Step.prod_nz Mist.kit q27 (W x) q28 rfl q1208 q231
       (Tropic.Step.sign_zero _ _ q328 q1215) :); have q1218 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q150 (Mist.Rule.bridge_lr q28 q31 false q331 q1217) :); have q1219 := (Tropic.Lin.plus _ _ _ _ _ q326 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 60))) q1218 :); have q1220 := (Tropic.Step.prod_nz Mist.kit q11 q16 q24 rfl q184 q1156 :); have q1221 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11)
       (Real.log q16)) (Real.log q24)) true (Mist.Rule.log_mul _ _ _ rfl q1220) :); have q1222 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q155 (Mist.Rule.bridge_lr q22 q27 false q1204 q1168) :); have q1223 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 61))) q1222 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 40))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q334 q1221) :); have q1224 := (Tropic.Lin.plus _ _ _ _ _ q1214 _
       (Tropic.Lin.plus _ _ _ _ _ q1219 _ q1223) :); (Tropic.Lin.finish Mist.kit q34 true q14 true (Tropic.Pack.spot (Nat.pow 113 24)) q65 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 8)))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 45)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 113 46)) (Tropic.Pack.spot (Nat.pow 113 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 45)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 48))
       (Tropic.Pack.spot (Nat.pow 113 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 47)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 24)) (Tropic.Pack.spot (Nat.pow 113 1)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 49)) (Tropic.Pack.spot (Nat.pow 113 0))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 4))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 27)) (Tropic.Pack.spot (Nat.pow 113 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 31))
       (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.spot (Nat.pow 113 26)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 50)) (Tropic.Pack.spot
       (Nat.pow 113 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 51))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 52)) (Tropic.Pack.spot (Nat.pow 113 53))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 51))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 54)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 55))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 54))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 56)))) 2)
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 57)) (Tropic.Pack.spot (Nat.pow 113 58))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 56))))) 2)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 59)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 58)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 60)) (Tropic.Pack.spot (Nat.pow 113 59))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 53)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 61))
       (Tropic.Pack.spot (Nat.pow 113 50))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 35)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot
       (Nat.pow 113 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 39))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 40)) (Tropic.Pack.spot (Nat.pow 113 41))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 39)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 35)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 41))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 55))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 46))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 48))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 49))) (Tropic.Pack.spot (Nat.pow 113 29))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 31))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 52))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 57)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 60)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 61))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 40))))))) (Tropic.Lin.plus _ _ _ _ _ q1160 _ q1224) 0
       (@Tropic.checked _ q34 _ 113 rfl rfl) q346 :) :); have q1227 := (Tropic.Step.prod_nz Mist.kit q2 (W x) q7 rfl q1226 q231 :); have q1228 := (Tropic.Step.of_zero Mist.kit q32 true (Mist.Rule.log_mul _ _ _ rfl q1227) :);
       have q1229 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 4)) q106 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 67))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q128 q1228) :); have q1230 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q9 _ q127) _ q1229 :); have q1231 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q1145) :); have q1232 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q8)
       (Real.log q7)) false q1231 :); have q1233 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 62)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q112 q1232) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 15)))
       (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q434 q436) :); have q1234 := (Tropic.Lin.plus _ _ _ _ _ q1230 _ (Tropic.Lin.plus _ _ _ _ _ q1233 _ q445) :); have q1250 := (fun (q1236 : ¬Tropic.Good Mist.kit true true q25) => have q1241 := (fun
       (q1239 : Tropic.Good Mist.kit false false q3) => have q1240 := (Tropic.Step.prod_sign Mist.kit q12 q3 q25 (@Eq.refl ℝ q25) false true (And.left (@Mist.Abs.basic K qi1 v c)) (Tropic.Step.of_zero Mist.kit q3 true q1239) :);
       (q1236 q1240 :) :); have q1243 := (fun (q1238 : ¬Tropic.Good Mist.kit false false (W y)) => Tropic.Step.prod_nz Mist.kit q3 (W y) q6 rfl q1241 q1238 (Tropic.Step.sign_zero _ _ q273 q1065) :);
       have q1244 := (Tropic.Step.of_zero Mist.kit (W y) true (Classical.byContradiction q1243) :); have q1245 := (@Iff.mpr (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true (W y)) (Mist.Rule.eq_sign _ _ true
       (Step.weight step)) q1244 :); have q1247 := (fun (q1237 : ¬Tropic.Good Mist.kit false false q12) => Tropic.Step.prod_nz Mist.kit q12 (W x) q13 rfl q1237 q231 (Tropic.Step.sign_zero _ _ q216 q1245) :);
       have q1248 := (Tropic.Step.prod_left Mist.kit q12 q3 q25 rfl (Classical.byContradiction q1247) :); (q1236 (Tropic.Step.of_zero Mist.kit q25 true q1248) :) :); have q1251 := (@Iff.mpr (Tropic.Good Mist.kit true true q23)
       (Tropic.Good Mist.kit true true q25) q266 (Classical.byContradiction q1250) :); have q1254 := (fun (q1235 : q20 ≤ q23) => have q1252 := (Mist.Rule.bridge_nn q20 q23 true (@Iff.mp _ _
       (Tropic.Op.leSub Mist.kit q20 q23) q1235) q1251 :); (Mist.Rule.bridge_np q20 q22 false (Tropic.Step.of_zero Mist.kit q256 false q606) q593 q1252 :) :); have q1255 := (Tropic.Op.orElim _ _ (@And.left _ _
       (@Mist.Ultra.sub K _ v _ _ qi2)) q1254 :); have q1256 := (@Iff.mp _ (Tropic.Good Mist.kit false false q292) (Tropic.Op.eqSub Mist.kit q2 q20) q1255 :); have q1257 := (Tropic.Step.of_zero Mist.kit q33 false
       (Mist.Rule.bridge_eq _ _ q1256) :); have q1258 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 68)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q120 q1257) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 40)))
       (@Tropic.Lin.ofGood _ q34 _ q9 _ _ _ q334 q597) :); have q1259 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q451 _ q574) _ (Tropic.Lin.plus _ _ _ _ _ q608 _ q1258) :); (Tropic.Lin.finish Mist.kit q34 true q9 true
       (Tropic.Pack.spot (Nat.pow 113 13)) (Tropic.spot_intro Mist.kit q34 13 q9 113 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 0))
       (Tropic.Pack.spot (Nat.pow 113 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 4)) (Tropic.Pack.spot
       (Nat.pow 113 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 65)) (Tropic.Pack.spot (Nat.pow 113 20)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 66))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 67)) (Tropic.Pack.spot (Nat.pow 113 63))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 66)))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 62)) (Tropic.Pack.spot (Nat.pow 113 63))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 12)))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 13)) (Tropic.Pack.spot (Nat.pow 113 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 2)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 113 15)) (Tropic.Pack.spot (Nat.pow 113 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 17)) (Tropic.Pack.spot
       (Nat.pow 113 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 16)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 113 24)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25))))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 113 1)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 27)) (Tropic.Pack.spot (Nat.pow 113 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 31)) (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.spot (Nat.pow 113 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 113 34)) (Tropic.Pack.spot (Nat.pow 113 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 36))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 68))
       (Tropic.Pack.spot (Nat.pow 113 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 65))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot
       (Nat.pow 113 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 39))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 40)) (Tropic.Pack.spot (Nat.pow 113 41))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 39)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 35)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 41))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 4)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 67))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 62)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 17))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 24)) 3) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 113 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 31))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.spot (Nat.pow 113 34))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 113 68)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 40))))))) (Tropic.Lin.plus _ _ _ _ _ q1234 _ q1259) 0 (@Tropic.checked _ q34 _ 113 rfl rfl) (Mist.Rule.bridge_s q5 q8 false q480 q563) :) :);
       have q1262 := (Tropic.Step.prod_nz Mist.kit q12 (W x) q13 rfl q1261 q231 :); have q1263 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log (W x))) (Real.log q13)) true
       (Mist.Rule.log_mul _ _ _ rfl q1262) :); have q1264 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro _ q34 22 _ 113 rfl rfl) q1263 :); have q1265 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 22))) q1264 _ q444 :); have q1266 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q107 _ q1052) _ (Tropic.Lin.plus _ _ _ _ _ q1053 _ q1265) :); have q1270 := (Mist.Rule.bridge_np q20 q22 false
       (Tropic.Step.of_zero Mist.kit q256 false q606) q593 :); have q1289 := (fun (q1267 : ¬q20 ≤ q23) => have q1269 := (@Iff.mp _ (Tropic.Good Mist.kit false false q292) (Tropic.Op.eqSub Mist.kit q2 q20) (@Tropic.Op.orElim _ _
       (@And.left _ _ (@Mist.Ultra.sub K _ v _ _ qi2)) q1267) :); have q1272 := (fun (q1268 : Tropic.Good Mist.kit false false q2) => Mist.Rule.bridge_np q2 q20 false (Tropic.Step.of_zero Mist.kit q292 false q1269) q1270
       (Tropic.Step.of_zero Mist.kit q2 true q1268) :); have q1274 := (Tropic.Step.prod_nz Mist.kit q2 (W x) q7 rfl q1272 q231 :); have q1275 := (Tropic.Step.of_zero Mist.kit q32 true (Mist.Rule.log_mul _ _ _ rfl q1274) :);
       have q1276 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 4)) q106 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 67))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q128 q1275) :); have q1277 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q9 _ q127) _ q1276 :); have q1282 := (Tropic.Step.of_zero Mist.kit q33 false (Mist.Rule.bridge_eq _ _ q1269) :); have q1283 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 68))
       (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q120 q1282) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 40))) (@Tropic.Lin.ofGood _ q34 _ q9 _ _ _ q334 q597) :); have q1284 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q451 _ q574) _ (Tropic.Lin.plus _ _ _ _ _ q608 _ q1283) :); have q1286 := (fun (q1273 : ¬Tropic.Good Mist.kit true true q7) => have q1278 := (Mist.Rule.bridge_l q8 q7 false
       (Tropic.Op.maxX Mist.kit q7 q6) q1273 :); have q1279 := (Tropic.Lin.ofGood _ _ true q9 false _ _ q112 q1278 :); have q1280 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 62)) q1279 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 15))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q434 q436) :); have q1281 := (Tropic.Lin.plus _ _ _ _ _ q1277 _ (Tropic.Lin.plus _ _ _ _ _ q1280 _ q445) :); (Tropic.Lin.finish Mist.kit q34 true q9 true (Tropic.Pack.spot
       (Nat.pow 113 13)) (Tropic.spot_intro Mist.kit q34 13 q9 113 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 0)) (Tropic.Pack.spot
       (Nat.pow 113 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 4)) (Tropic.Pack.spot (Nat.pow 113 5)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 65)) (Tropic.Pack.spot (Nat.pow 113 20))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 113 66))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 67)) (Tropic.Pack.spot (Nat.pow 113 63))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 66))))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 62)) (Tropic.Pack.spot (Nat.pow 113 63))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 12))))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 13)) (Tropic.Pack.spot (Nat.pow 113 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 2)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 113 15)) (Tropic.Pack.spot (Nat.pow 113 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 17)) (Tropic.Pack.spot (Nat.pow 113 18)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 16)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 24))
       (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25))))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 113 1)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 27)) (Tropic.Pack.spot (Nat.pow 113 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28)))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 113 31)) (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.spot (Nat.pow 113 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 113 34)) (Tropic.Pack.spot (Nat.pow 113 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 36))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 68)) (Tropic.Pack.spot
       (Nat.pow 113 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 65))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 27)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 39))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 40)) (Tropic.Pack.spot (Nat.pow 113 41))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 39)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 35)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 41))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 4)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 67))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 62)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 17)))
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 24)) 3) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 29))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 31))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.spot (Nat.pow 113 34))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 68))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 40))))))) (Tropic.Lin.plus _ _ _ _ _ q1281 _ q1284) 0 (@Tropic.checked _ q34 _ 113 rfl rfl) (Mist.Rule.bridge_s q5 q8 false q480 q563) :) :);
       have q1287 := (Tropic.Step.sign_zero _ _ q295 (Classical.byContradiction q1286) :); (Tropic.Step.prod_nz Mist.kit q2 (W x) q7 rfl q1272 q231 q1287 :) :); have q1290 := (@Iff.mp _ (Tropic.Good Mist.kit true true
       (Tropic.Op.sub Mist.kit q20 q23)) (Tropic.Op.leSub Mist.kit q20 q23) (Classical.byContradiction q1289) :); have q1291 := (Tropic.Lin.ofGood _ _ true q9 true _ _ (@Tropic.spot_intro _ q34 37 _ 113 rfl rfl)
       (Mist.Rule.bridge_lr q20 q23 false q1290 q1270) :); have q1292 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 34)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q82 q607) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 113 37))) q1291 :); have q1294 := (Tropic.Step.prod_nz Mist.kit q12 q3 q25 rfl q1261 q635 :); have q1295 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log q3))
       (Real.log q25)) false (Mist.Rule.log_mul _ _ _ rfl q1294) :); have q1296 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 40))) (@Tropic.Lin.ofGood _ q34 _ q9 _ _ _ q334 q597) (Tropic.Pack.spot
       (Nat.pow 113 43)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q1293 q1295) :); have q1297 := (Tropic.Lin.plus _ _ _ _ _ q451 (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q197 q571) :);
       have q1298 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 31))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q72 q573) (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Lin.ofGood _ _ true q9 false _ _ q78 q249) :);
       have q1299 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q1297 _ q1298) _ (Tropic.Lin.plus _ _ _ _ _ q1292 _ q1296) :);
       (Tropic.Lin.finish Mist.kit q34 true q9 true (Tropic.Pack.spot (Nat.pow 113 13)) (@Tropic.spot_intro _ _ 13 _ 113 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 8)))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 0)) (Tropic.Pack.spot (Nat.pow 113 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 113 4)) (Tropic.Pack.spot (Nat.pow 113 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 3))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 113 6)) (Tropic.Pack.spot (Nat.pow 113 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 9)) (Tropic.Pack.spot
          (Nat.pow 113 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 11)) (Tropic.Pack.spot (Nat.pow 113 10))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 113 12)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 13)) (Tropic.Pack.spot (Nat.pow 113 12))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 113 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 2)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 113 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 15)) (Tropic.Pack.spot (Nat.pow 113 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 14)))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 17)) (Tropic.Pack.spot (Nat.pow 113 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 113 19)) (Tropic.Pack.spot (Nat.pow 113 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 21)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 22))
          (Tropic.Pack.spot (Nat.pow 113 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 21)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 7)))))))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 24)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 113 25))))) 3) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 1)) 4))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 27)) (Tropic.Pack.spot (Nat.pow 113 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 29)) (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 31))
          (Tropic.Pack.spot (Nat.pow 113 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 33)) (Tropic.Pack.spot
          (Nat.pow 113 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 32))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 34)) (Tropic.Pack.spot (Nat.pow 113 35))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 113 36)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 37)) (Tropic.Pack.spot (Nat.pow 113 38))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 113 36)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.spot (Nat.pow 113 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 39)))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 40)) (Tropic.Pack.spot (Nat.pow 113 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 39)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 113 35)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 41)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 19)) (Tropic.Pack.spot (Nat.pow 113 6))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 113 42))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 43)) (Tropic.Pack.spot (Nat.pow 113 44))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 113 42))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 38)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 44)))))))))) (Tropic.Pack.spot (Nat.pow 113 4))) (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 113 9))) (Tropic.Pack.spot (Nat.pow 113 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 17))))
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 22))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 25))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 113 24)) 3) (Tropic.Pack.spot (Nat.pow 113 29))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 31))) (Tropic.Pack.spot (Nat.pow 113 33)))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 113 34)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 37)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 40))) (Tropic.Pack.spot (Nat.pow 113 43))))))
          (Tropic.Lin.plus _ _ _ _ _ q1266 _ q1299) 0 (@Tropic.checked _ q34 _ 113 rfl rfl) (Mist.Rule.bridge_s q5 q8 false q480 q563) :)
     exact Classical.byContradiction q1301)

end TaylorCover
end SAV.Trap
