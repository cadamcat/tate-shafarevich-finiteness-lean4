-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.EC.World
import Mathlib.Topology.MetricSpace.Contracting

/-!
# A Hensel lemma for near-diagonal systems

Suppose the system has the form `X_i^(n i) - c + error_i`; on a closed
polydisc of radii `ρ i`, with `(ρ i)^(n i) = |c|`, suppose each `error_i`
has size and (normalized) Lipschitz constant strictly smaller than `|c|`.
We count the zeros there: `∏ i, n i`, provided the exponents are units.
Furthermore they are separated at the scale of this disc. The proof is by
Banach contraction after extracting roots.

Only the nonarchimedean case, in algebraically closed, complete
`World` coordinates.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
namespace SAV.Inner

section Root
open Polynomial
variable {w : World} [Mist.Ultra w.v] {n : ℕ}

private theorem grid_card (hn : 0 < n) {c : ℂ} (hc : c ≠ 0) :
    (nthRootsFinset n c).card = n := by
  have hd := nodup_roots (separable_X_pow_sub_C c (Nat.cast_ne_zero.mpr hn.ne') hc)
  rw [nthRootsFinset_def, nthRoots, Multiset.toFinset_card_of_nodup hd,
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_X_pow_sub_C]

/-- Choose an `n`th root reducing to 1, if one exists. -/
private def branch (w : World) (n : ℕ) (x : ℂ) : ℂ :=
  Classical.epsilon fun y => y ^ n = x ∧ w.v (y - 1) < 1

omit [Mist.Ultra w.v] in
/-- Such a root exists when the input reduces to 1: the product of the
root distances from 1 is strictly less than one. -/
private theorem branch_spec (hn : 0 < n) {x : ℂ} (hx : w.v (x - 1) < 1) :
    branch w n x ^ n = x ∧ w.v (branch w n x - 1) < 1 := by
  suffices ∃ y : ℂ, y ^ n = x ∧ w.v (y - 1) < 1 from Classical.epsilon_spec this
  by_contra! H
  apply ((w.v.map_sub _ _).trans_lt hx).not_ge
  have h := (IsAlgClosed.splits (X ^ n - C x)).eval_eq_prod_roots 1
  rw [eval_sub, eval_pow, eval_X, one_pow, eval_C,
    (monic_X_pow_sub_C x hn.ne').leadingCoeff, one_mul,
    Finset.prod_multiset_map_count] at h
  rw [h, map_prod]
  refine Finset.one_le_prod fun y hy => ?_
  have := H y ((mem_nthRoots hn).mp (Multiset.mem_toFinset.mp hy))
  rw [map_pow, w.v.map_sub]
  exact one_le_pow₀ this

/-- On the open unit neighborhood of 1, raising to a unit exponent preserves
distance: the divided difference reduces to that exponent. -/
private theorem pow_distance (hn : 0 < n) (hu : w.v (n : ℂ) = 1)
    {x y : ℂ} (hx : w.v (x - 1) < 1) (hy : w.v (y - 1) < 1) :
    w.v (x ^ n - y ^ n) = w.v (x - y) := by
  have mul {a b : ℂ} (ha : w.v (a - 1) < 1) (hb : w.v (b - 1) < 1) :
      w.v (a * b - 1) < 1 := by
    rw [show a * b - 1 = (a - 1) * b + (b - 1) by ring]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := (a - 1) * b
     let q3 := DFunLike.coe (World.v w) (q2 + (b - 1))
     let q4 := Tropic.Step.one Mist.kit
     let q5 := DFunLike.coe (World.v w) (b - 1)
     let q6 := Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q5)
     let q7 := DFunLike.coe (World.v w) 1
     let q8 := DFunLike.coe (World.v w) (a - 1)
     let q9 := Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q8)
     let q10 := DFunLike.coe (World.v w) q2
     let q11 := DFunLike.coe (World.v w) b
     let q12 := Tropic.Op.mul Mist.kit q8 q11
     let q13 : (Tropic.Basis Mist.kit) := { base := 29, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q6) fun h => Real.log q5) (Tropic.fork Mist.kit 2 (fun h => Real.log q4)
                                              fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q5))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q7) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q3))
                                              (Tropic.fork Mist.kit 6 (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q3)))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h =>
       q9) fun h => Real.log q8) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q10)) fun h => Real.log q10)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit
       (Real.log q11) (Real.log q7)) fun h => Real.log q11) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q11)) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q8) (Real.log q11)) (Real.log q12)) fun h => Real.log q12)))) }
     have q14 := Tropic.spot_intro Mist.kit q13 3 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q5)) 29 rfl rfl
     have q15 := Tropic.spot_intro Mist.kit q13 1 (Real.log q5) 29 rfl rfl
     have q16 := Tropic.spot_intro Mist.kit q13 4 (Real.log q7) 29 rfl rfl
     have q17 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q5)
     have q18 := Tropic.spot_intro Mist.kit q13 2 (Real.log q4) 29 rfl rfl
     have q19 := Mist.Rule.eq_log _ q4 (@Mist.Abs.one ℂ Complex.instField (World.v w))
     have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ q16 q17) _ (Tropic.Lin.req _ _ _ _ q16 _ _ q18 q19)
     have q21 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q5)
     have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 0 q6 29 rfl rfl) _ _ q15 _ _ q18 q21
     have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) _ q20
     have q25 := Tropic.spot_intro Mist.kit q13 5 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q3)) 29 rfl rfl
     have q26 := Tropic.spot_intro Mist.kit q13 6 (Real.log q3) 29 rfl rfl
     have q27 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q3)
     have q28 := Tropic.spot_intro Mist.kit q13 9 (Real.log q8) 29 rfl rfl
     have q29 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q8)
     have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 8 q9 29 rfl rfl) _ _ q28 _ _ q18 q29
     have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q25 _ _ q26 _ _ q18 q27) _ (Tropic.Lin.rzNeg _ _ _ q30)
     have q32 := Tropic.spot_intro Mist.kit q13 10 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q10)) 29 rfl rfl
     have q33 := Tropic.spot_intro Mist.kit q13 11 (Real.log q10) 29 rfl rfl
     have q34 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q10)
     have q35 := Tropic.spot_intro Mist.kit q13 13 (Real.log q11) 29 rfl rfl
     have q36 := Tropic.Op.subRow Mist.kit (Real.log q11) (Real.log q7)
     have q37 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q13 12 _ 29 rfl rfl) _ _ q16 _ _ q35 q36
     have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q32 _ _ q33 _ _ q26 q34) _ q37
     have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q13 _ _ q28 _ _ q35 _ _ (@Tropic.spot_intro _ q13 14 _ 29 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q13 _ (@Tropic.Lin.radd _ q13 _ _ (@Tropic.spot_intro _ q13 15 _ 29 rfl rfl) _ _
       (@Tropic.spot_intro _ q13 16 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ q13 14 _ 29 rfl rfl) (@Tropic.Op.subRow _ _ _)))
     have q40 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q13 _ _ q33 _ _ (@Tropic.spot_intro _ q13 16 _ 29 rfl rfl) (@Mist.Rule.eq_log q10 q12 (@Mist.Abs.mul _ _ _ _ b)))
     have q41 := Tropic.Lin.rzPlus _ _ _ q40 _ (@Tropic.Lin.rzNeg _ q13 _ (Tropic.Lin.req _ _ _ _ q16 _ _ q18 q19))
     have q42 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q31 _ q38) _ (Tropic.Lin.rzPlus _ _ _ q39 _ q41)
     have q43 := Tropic.Step.of_zero Mist.kit (Real.log q4) true Real.log_one
     have q49 := fun (q47 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q5)) => @Iff.mp (q5 < 1) _ (Tropic.Op.ltNot Mist.kit q5 q4) hb (@Iff.mpr _ _ (@Tropic.Op.leSub _ q4 q5) q47)
     have q50 := Mist.Rule.bridge_pn q4 q5 false q49 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     have q55 := Tropic.spot_intro Mist.kit q13 7 (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q3)) 29 rfl rfl
     have q56 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log q3)
     have q57 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q55 _ _ q26 _ _ q15 q56)
     have q58 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) _ q57
     have q59 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q25 _ _ q26 _ _ q18 q27) _ q58
     have q76 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (a - 1) b
     have q103 := fun (q101 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q8)) => @Iff.mp (q8 < 1) _ (Tropic.Op.ltNot Mist.kit q8 q4) ha (@Iff.mpr _ _ (@Tropic.Op.leSub _ q4 q8) q101)
     have q115 := fun (q113 : Tropic.Good Mist.kit true true q7) => Mist.Rule.bridge_pn q4 q5 false q49 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (@Iff.mp _ _ (@Mist.Rule.eq_sign q7 q4 _ (@Mist.Abs.one ℂ Complex.instField
       (World.v w))) q113)
     have q129 := fun (q1 : ¬q3 < 1) => have q45 := (fun (q44 : ¬Tropic.Op.le Mist.kit q4 q3) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot _ q3 q4) q44) :); have q46 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q3))
       (Tropic.Op.leSub Mist.kit q4 q3) (Classical.byContradiction q45) :); have q51 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q25 (Mist.Rule.bridge_lr q4 q3 false q46 q50) :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q18 q43) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q42) _ q52 :);
       have q62 := (Tropic.Lin.ofGood _ _ true q6 true _ _ q25 (Mist.Rule.bridge_lr q4 q3 false q46 q50) :); have q67 := (fun (q65 : Tropic.Good Mist.kit true true q3) => Mist.Rule.bridge_pn q4 q5 false q49 (@And.left _ _
       (@Mist.Abs.basic _ _ _ _)) (Mist.Rule.bridge_nn q4 q3 true q46 q65) :); have q70 := (fun (q54 : ¬DFunLike.coe (World.v w) (q2 + (b - 1)) ≤ q10) => have q60 := (@Iff.mp _ (Tropic.Good Mist.kit false false
       (Tropic.Op.sub Mist.kit q5 q3)) (Tropic.Op.eqSub Mist.kit q5 q3) (@Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.add _ _ _ q2 _ qi1)) q54) :); have q61 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q5)
       (Real.log q3)) false (Mist.Rule.bridge_eq _ _ q60) :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) q62 (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q55 q61) :);
       have q64 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q59) _ q63 :); have q68 := (Mist.Rule.bridge_np q5 q3 false (Tropic.Step.of_zero _ _ false q60) q67 :); (Tropic.Lin.finish Mist.kit q13 true q6 true
       (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.spot_intro Mist.kit q13 0 q6 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.spot (Nat.pow 29 7)))) q64 0 (@Tropic.checked _ q13 _ 29 rfl rfl) (Mist.Rule.bridge_s q4 q5 false q49 q68) :) :); have q71 := (@Iff.mp _
       (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q10)) (Tropic.Op.leSub Mist.kit q3 q10) (Classical.byContradiction q70) :); have q72 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q32
       (Mist.Rule.bridge_lr q3 q10 false q71 q67) :); have q81 := (fun (q75 : Tropic.Good Mist.kit true true q11) => have q77 := (Tropic.Step.prod_sign _ q8 _ q12 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q75 :);
       have q78 := (@Iff.mpr (Tropic.Good Mist.kit true true q10) (Tropic.Good Mist.kit true true q12) (Mist.Rule.eq_sign _ _ true q76) q77 :); have q79 := (Mist.Rule.bridge_nn q4 q3 true q46 (Mist.Rule.bridge_nn q3 q10 true q71 q78) :);
       (Mist.Rule.bridge_pn q4 q5 false q49 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q79 :) :); have q89 := (fun (q84 : Tropic.Good Mist.kit false false q8) => have q85 := (Tropic.Step.prod_sign _ _ q11 q12 rfl _ false
       (Tropic.Step.of_zero Mist.kit q8 true q84) (@And.left _ _ (@Mist.Abs.basic _ _ _ b)) :); have q86 := (@Iff.mpr (Tropic.Good Mist.kit true true q10) (Tropic.Good Mist.kit true true q12) (Mist.Rule.eq_sign _ _ true q76) q85 :);
       have q87 := (Mist.Rule.bridge_nn q4 q3 true q46 (Mist.Rule.bridge_nn q3 q10 true q71 q86) :); (Mist.Rule.bridge_pn q4 q5 false q49 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q87 :) :); have q95 := (fun
       (q90 : Tropic.Good Mist.kit false false q11) => have q91 := (Tropic.Step.prod_sign _ q8 _ q12 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q11 true q90) :); have q92 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q10) (Tropic.Good Mist.kit true true q12) (Mist.Rule.eq_sign _ _ true q76) q91 :); have q93 := (Mist.Rule.bridge_nn q4 q3 true q46 (Mist.Rule.bridge_nn q3 q10 true q71 q92) :);
       (Mist.Rule.bridge_pn q4 q5 false q49 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q93 :) :); have q96 := (Tropic.Step.prod_nz Mist.kit q8 q11 q12 rfl q89 q95 :); have q97 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q11)) (Real.log q12)) false (Mist.Rule.log_mul _ _ _ rfl q96) :); have q98 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro _ q13 15 _ 29 rfl rfl) q97 :); have q109 := (fun
       (q104 : Tropic.Good Mist.kit true true q8) => have q105 := (Tropic.Step.prod_sign _ _ q11 q12 rfl _ false q104 (@And.left _ _ (@Mist.Abs.basic _ _ _ b)) :); have q106 := (@Iff.mpr (Tropic.Good Mist.kit true true q10)
       (Tropic.Good Mist.kit true true q12) (Mist.Rule.eq_sign _ _ true q76) q105 :); have q107 := (Mist.Rule.bridge_nn q4 q3 true q46 (Mist.Rule.bridge_nn q3 q10 true q71 q106) :); (Mist.Rule.bridge_pn q4 q5 false q49 (@And.left _ _
       (@Mist.Abs.basic _ _ _ _)) q107 :) :); have q111 := (fun (q24 : ¬q7 ≤ DFunLike.coe (World.v w) (b - 1)) => have q73 := (Tropic.Op.orElim _ _ (@And.left _ _ (@And.right _ _ (@Mist.Ultra.sub _ _ _ b _ qi1))) q24 :);
       have q74 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q11 q7)) (Tropic.Op.eqSub Mist.kit q11 q7) q73 :); have q82 := (Mist.Rule.bridge_lr q11 q7 false (Tropic.Step.of_zero _ _ true q74) q81 :);
       have q83 := (Tropic.Lin.ofGood _ _ true q9 true _ _ (@Tropic.spot_intro _ q13 12 _ 29 rfl rfl) q82 :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) q83 (Tropic.Pack.spot
       (Nat.pow 29 15)) q98 :); have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) q72 _ q99 :); (Tropic.Lin.finish Mist.kit q13 true q9 true (Tropic.Pack.spot (Nat.pow 29 8))
       (Tropic.spot_intro Mist.kit q13 8 q9 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot
       (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 15)) (Tropic.Pack.spot
       (Nat.pow 29 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16)))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.spot (Nat.pow 29 15)))))
       (Tropic.Lin.plus _ _ _ _ _ q53 _ q100) 0 (@Tropic.checked _ q13 _ 29 rfl rfl) (Mist.Rule.bridge_s q4 q8 false q103 q109) :) :); have q112 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q5))
       (Tropic.Op.leSub Mist.kit q7 q5) (Classical.byContradiction q111) :); have q116 := (Tropic.Lin.ofGood _ _ true q6 true _ _ q14 (Mist.Rule.bridge_lr q7 q5 false q112 q115) :); have q117 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q6 _ q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q116 :); have q124 := (fun (q118 : q11 ≤ q7) => have q119 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q7))
       (Tropic.Op.leSub Mist.kit q11 q7) q118 :); have q120 := (Tropic.Lin.ofGood _ _ true q9 true _ _ (@Tropic.spot_intro _ q13 12 _ 29 rfl rfl) (Mist.Rule.bridge_lr q11 q7 false q119 q81) :); have q121 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) q120 (Tropic.Pack.spot (Nat.pow 29 15)) q98 :); have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) q72 _ q121 :);
       (Tropic.Lin.finish Mist.kit q13 true q9 true (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.spot_intro Mist.kit q13 8 q9 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 11)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14)))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 15)) (Tropic.Pack.spot (Nat.pow 29 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 29 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 12))) (Tropic.Pack.spot (Nat.pow 29 15))))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q122) 0 (@Tropic.checked _ q13 _ 29 rfl rfl) (Mist.Rule.bridge_s q4 q8 false q103 q109) :) :); have q125 := (Tropic.Op.orElim _ _
       (@And.right _ _ (@And.right _ _ (@Mist.Ultra.sub _ _ _ b _ qi1))) q124 :); have q126 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q5 q11)) (Tropic.Op.eqSub Mist.kit q5 q11) q125 :);
       have q127 := (Mist.Rule.bridge_np q5 q11 false (Tropic.Step.of_zero _ _ false q126) q81 :);
       (Tropic.Lin.finish Mist.kit q13 true q6 true (Tropic.Pack.spot (Nat.pow 29 0)) (@Tropic.spot_intro _ _ 0 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 1)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) q117 0
          (@Tropic.checked _ q13 _ 29 rfl rfl) (Mist.Rule.bridge_s q4 q5 false q49 q127) :)
     exact Classical.byContradiction q129)
  have pow {a : ℂ} (ha : w.v (a - 1) < 1) (k : ℕ) : w.v (a ^ k - 1) < 1 := by
    induction k with
    | zero => simp
    | succ _ ih => rw [pow_succ]; exact mul ih ha
  let f i := x ^ i * y ^ (n - 1 - i)
  have h : w.v (∑ i ∈ Finset.range n, (f i - 1)) < 1 :=
    (Mist.Ultra.na.apply_sum_le_sup (Finset.nonempty_range_iff.mpr hn.ne')).trans_lt
      ((Finset.sup'_lt_iff ..).mpr fun _ _ => mul (pow hx _) (pow hy _))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one] at h
  rw [← geom_sum₂_mul, map_mul, show w.v (∑ i ∈ Finset.range n, f i) = 1 by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := DFunLike.coe (World.v w) (∑ i ∈ Finset.range n, f i)
     let q3 := Tropic.Step.one Mist.kit
     let q4 := DFunLike.coe (World.v w) (∑ x ∈ Finset.range n, f x - Nat.cast n)
     let q5 := Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)
     let q6 := DFunLike.coe (World.v w) (Nat.cast n)
     let q7 := Real.log q2
     let q8 := Tropic.Op.sub Mist.kit q7 (Real.log q3)
     let q9 : (Tropic.Basis Mist.kit) := { base := 11, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Real.log q6))
                                             (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q4)) fun h => q8) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => Tropic.Op.sub Mist.kit q7
       (Real.log q6))) }
     have q10 := Tropic.spot_intro Mist.kit q9 1 (Real.log q4) 11 rfl rfl
     have q11 := Tropic.spot_intro Mist.kit q9 2 (Real.log q3) 11 rfl rfl
     have q12 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q4)
     have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q9 0 q5 11 rfl rfl) _ _ q10 _ _ q11 q12
     have q14 := Tropic.spot_intro Mist.kit q9 3 (Real.log q6) 11 rfl rfl
     have q15 := Tropic.Lin.req _ _ _ _ q14 _ _ q11 (Mist.Rule.eq_log _ q3 hu)
     have q16 := Tropic.spot_intro Mist.kit q9 4 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q4)) 11 rfl rfl
     have q17 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q4)
     have q18 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q10 _ _ q14 q17)
     have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q18
     have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q9 5 q8 11 rfl rfl) _ _ q11 _ _ (Tropic.spot_intro Mist.kit q9 6 q7 11 rfl rfl) (Tropic.Op.subRow Mist.kit q7 (Real.log q3))
     have q22 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q9 7 _ 11 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro Mist.kit q9 6 q7 11 rfl rfl) (Tropic.Op.subRow Mist.kit q7 (Real.log q6))
     have q23 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q22)
     have q24 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23)
     let q31 := Tropic.Op.sub Mist.kit q2 q3
     have q35 := fun (q33 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q4)) => @Iff.mp (q4 < 1) _ (Tropic.Op.ltNot Mist.kit q4 q3) h (@Iff.mpr _ _ (@Tropic.Op.leSub _ q3 q4) q33)
     have q36 := Mist.Rule.bridge_pn q3 q4 false q35 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     have q38 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus _ q9 _ (@Tropic.Lin.rzNeg _ q9 _ q21) _ (@Tropic.Lin.rzPlus _ q9 _ (@Tropic.Lin.rzNeg _ q9 _ q15) _ q22))
     have q39 := Tropic.spot_intro Mist.kit q9 7 (Tropic.Op.sub Mist.kit q7 (Real.log q6)) 11 rfl rfl
     have q51 := fun (q49 : Tropic.Good Mist.kit true true q6) => Mist.Rule.bridge_pn q3 q4 false q35 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (@Iff.mp _ _ (@Mist.Rule.eq_sign q6 q3 _ hu) q49)
     have q62 := fun (q1 : ¬q2 = 1) => have q54 := (fun (q20 : ¬DFunLike.coe (World.v w) (Nat.cast n) ≤ DFunLike.coe (World.v w) (∑ x ∈ Finset.range n, f x - Nat.cast n)) => have q25 := (Tropic.Op.orElim _ _ (@And.left _ _ (@And.right _ _
       (@Mist.Ultra.sub _ _ _ _ _ qi1))) q20 :); have q26 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q2 q6)) (Tropic.Op.eqSub Mist.kit q2 q6) q25 :); have q27 := (Tropic.Step.of_zero Mist.kit
       (Tropic.Op.sub Mist.kit q7 (Real.log q6)) false (Mist.Rule.bridge_eq _ _ q26) :); have q28 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro _ q9 7 _ 11 rfl rfl) q27 :); have q29 := (Tropic.Lin.plus _ _ _ _ _ q24
       (Tropic.Pack.spot (Nat.pow 11 7)) q28 :); have q40 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q7 (Real.log q6)) true (Mist.Rule.bridge_eq _ _ q26) :); have q41 := (Tropic.Lin.plus _ _ _ _ _ q38 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q39 q40) :); have q43 := (fun (q37 : ¬Tropic.Good Mist.kit true true q8) => Tropic.Lin.finish Mist.kit q9 true q8 true (Tropic.Pack.spot (Nat.pow 11 5))
       (Tropic.spot_intro Mist.kit q9 5 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) q41 0 (@Tropic.checked _ q9 _ 11 rfl rfl) q37 :); have q45 := (fun
       (q32 : ¬Tropic.Good Mist.kit true true q31) => Mist.Rule.bridge_s q2 q3 false q32 q36 (Classical.byContradiction q43) :); have q48 := (fun (q30 : Tropic.Good Mist.kit true false q31) => have q46 := (Tropic.Step.sign_zero _ _ q30
       (Classical.byContradiction q45) :); have q47 := (@Iff.mpr (q2 = 1) (Tropic.Good Mist.kit false false q31) (Tropic.Op.eqSub Mist.kit q2 q3) q46 :); (q1 q47 :) :); have q52 := (Mist.Rule.bridge_np q2 q6 false
       (Tropic.Step.of_zero _ _ false q26) q51 :); (Tropic.Lin.finish Mist.kit q9 true q8 false (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro Mist.kit q9 5 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))))) (Tropic.Pack.spot
       (Nat.pow 11 7))) q29 0 (@Tropic.checked _ q9 _ 11 rfl rfl) (Mist.Rule.bridge_sr q2 q3 false q48 q52) :) :); have q55 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q4)) (Tropic.Op.leSub Mist.kit q6 q4)
       (Classical.byContradiction q54) :); have q56 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q16 (Mist.Rule.bridge_lr q6 q4 false q55 q51) :); have q57 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q19) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 4))) q56 :); have q60 := (fun (q58 : Tropic.Good Mist.kit true true q4) => Mist.Rule.bridge_pn q3 q4 false q35 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (@Iff.mp _ _ (@Mist.Rule.eq_sign q6 q3 _ hu)
       (@Mist.Rule.bridge_nn q6 q4 _ q55 q58)) :); (Tropic.Lin.finish Mist.kit q9 true q5 true (Tropic.Pack.spot (Nat.pow 11 0)) (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot
                                                      (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) q57 0 (@Tropic.checked _ q9 _ 11 rfl rfl)
                                                      (Mist.Rule.bridge_s q3 q4 false q35 q60) :)
     exact Classical.byContradiction q62), one_mul]

end Root

variable {ι : Type*} [Fintype ι]

/-- Banach contraction on a closed unit polydisc, transporting to standard
complete coordinates just in this lemma. -/
private theorem fixed (w : World) [Mist.Ultra w.v]
    (f : (ι → ℂ) → ι → ℂ) (hmap : ∀ x, (∀ i, w.v (x i) ≤ 1) → ∀ i, w.v (f x i) ≤ 1)
    {K : ℝ} (hK : 0 ≤ K) (hK' : K < 1)
    (hlip : ∀ x y, (∀ i, w.v (x i) ≤ 1) → (∀ i, w.v (y i) ≤ 1) →
      ∀ d, 0 ≤ d → (∀ i, w.v (x i - y i) ≤ d) → ∀ i, w.v (f x i - f y i) ≤ K * d) :
    ∃! x, (∀ i, w.v (x i) ≤ 1) ∧ f x = x := by
  cases w with
  | inf g => exact (World.not_ultra g inferInstance).elim
  | @fin p e =>
    let B := Metric.closedBall (0 : ι → Cp p) 1
    letI : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
    letI : Nonempty B := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
    let E : (ι → ℂ) ≃ (ι → Cp p) := Equiv.piCongrRight (fun _ => e.toEquiv)
    have mem x : E x ∈ B ↔ ∀ i, (World.fin e).v (x i) ≤ 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      rfl
    have inv (x : B) := (mem (E.symm x.val)).mp (by simp)
    have edist x y {d : ℝ} (hd : 0 ≤ d) :
        dist (E x) (E y) ≤ d ↔ ∀ i, (World.fin e).v (x i - y i) ≤ d := by
      rw [dist_pi_le_iff hd]
      simp only [World.v_fin, map_sub, dist_eq_norm]
      rfl
    let g (x : B) : B := ⟨E (f (E.symm x.val)), (mem _).mpr (hmap _ (inv x))⟩
    have hg : ContractingWith ⟨K, hK⟩ g := by
      refine ⟨hK', LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
      apply (edist _ _ (mul_nonneg hK dist_nonneg)).mpr
      exact hlip _ _ (inv x) (inv y) _ dist_nonneg ((edist _ _ dist_nonneg).mp
        (by rw [E.apply_symm_apply, E.apply_symm_apply]; exact le_rfl))
    let t := ContractingWith.fixedPoint g hg
    refine ⟨E.symm t.val, ⟨inv t, E.injective ?_⟩, ?_⟩
    · rw [E.apply_symm_apply]
      exact congrArg Subtype.val hg.fixedPoint_isFixedPt
    · rintro x ⟨hx, hfx⟩
      apply E.injective
      rw [E.apply_symm_apply]
      let z : B := ⟨E x, (mem _).mpr hx⟩
      have : g z = z := by
        apply Subtype.ext
        change E (f (E.symm (E x))) = E x
        rw [E.symm_apply_apply, hfx]
      exact congrArg Subtype.val (hg.fixedPoint_unique this)

/-- Deviation from the exact diagonal system. -/
def error (n : ι → ℕ) (c : ℂ) (f : ι → (ι → ℂ) → ℂ) (i : ι) (x : ι → ℂ) :=
  f i x - ((x i) ^ n i - c)

/-- Small Lipschitz perturbation of the system `X_i^(n i) - c`. -/
structure NearDiagonal (w : World) (n : ι → ℕ) (c : ℂ)
    (ρ : ι → ℝ) (f : ι → (ι → ℂ) → ℂ) (B : ℝ) : Prop where
  positive (i) : 0 < n i
  unit (i) : w.v (n i : ℂ) = 1
  small : B < w.v c
  nonneg : 0 ≤ B
  pos (i) : 0 < ρ i
  scale (i) : ρ i ^ n i = w.v c
  bound {x} (hx : ∀ i, w.v (x i) ≤ ρ i) (i) : w.v (error n c f i x) ≤ B
  lip {x y} (hx : ∀ i, w.v (x i) ≤ ρ i) (hy : ∀ i, w.v (y i) ≤ ρ i)
    {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, w.v (x i - y i) ≤ ρ i * d) (i) :
    w.v (error n c f i x - error n c f i y) ≤ B * d

namespace NearDiagonal
variable {w : World} [Mist.Ultra w.v] {n : ι → ℕ} {c : ℂ}
    {ρ : ι → ℝ} {f : ι → (ι → ℂ) → ℂ} {B : ℝ}
    (H : NearDiagonal w n c ρ f B) {x y : ι → ℂ}
include H

section
omit [Fintype ι]
omit [Mist.Ultra w.v] in
theorem cpos : 0 < w.v c := H.nonneg.trans_lt H.small

/-- At any solution, all radii are attained. -/
theorem radius (hx : ∀ i, w.v (x i) ≤ ρ i) (hz : ∀ i, f i x = 0) (i) :
    w.v (x i) = ρ i := by
  have he := (H.bound hx i).trans_lt H.small
  rw [error, hz, zero_sub, w.v.map_neg] at he
  apply (pow_left_inj₀ (w.v.nonneg _) (H.pos i).le (H.positive i).ne').mp
  rw [H.scale, ← map_pow]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := DFunLike.coe (World.v w) (x i ^ n i)
   have q3 := Tropic.Op.eqSub Mist.kit q2 (DFunLike.coe (World.v w) c)
   have q5 := Tropic.Op.ltNot Mist.kit (DFunLike.coe (World.v w) (x i ^ n i - c) :) (DFunLike.coe (World.v w) c)
   have q6 := Tropic.Op.leSub Mist.kit (DFunLike.coe (World.v w) c) (DFunLike.coe (World.v w) (x i ^ n i - c) :)
   have q9 := fun (q4 : (DFunLike.coe (World.v w) c ≤ DFunLike.coe (World.v w) (x i ^ n i - c) :)) => have q7 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (DFunLike.coe (World.v w) c) (DFunLike.coe (World.v w)
     (x i ^ n i - c))) :) q6 q4 :); have q8 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (DFunLike.coe (World.v w) c) (DFunLike.coe (World.v w) (x i ^ n i - c))) :) q6 q7 :); (Iff.mp q5 he q8 :)
   have q10 := Tropic.Op.orElim _ _ (@And.left _ _ (@And.right _ _ (@Mist.Ultra.sub _ _ _ _ c qi1))) q9
   let q11 : ℝ := Tropic.Op.sub Mist.kit q2 (DFunLike.coe (World.v w) c)
   have q12 := @Iff.mp _ (Tropic.Good Mist.kit false false q11) q3 q10
   have q13 := @Iff.mpr _ (Tropic.Good Mist.kit false false q11) q3 q12
   have q14 := fun (q1 : ¬q2 = DFunLike.coe (World.v w) c) => q1 q13
   exact Classical.byContradiction q14)

end

/-- Lower bound in a neighborhood of a solution. In particular, distinct
solutions are separated. -/
theorem lower (hx : ∀ i, w.v (x i) ≤ ρ i) (hz : ∀ i, f i x = 0)
    (hy : ∀ i, w.v (y i - x i) < ρ i)
    (j) : ∃ i, w.v c * w.v (y j - x j) ≤ ρ j * w.v (f i y) := by
  have hr := H.radius hx hz
  have hy' i : w.v (y i) ≤ ρ i := by (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1
                                      let q2 := DFunLike.coe (World.v w) (y i)
                                      let q3 := DFunLike.coe (World.v w) (y i - x i)
                                      let q4 := Real.log q3
                                      let q5 := Tropic.Op.sub Mist.kit (Real.log (ρ i)) q4
                                      let q6 := DFunLike.coe (World.v w) (x i)
                                      let q7 := Real.log q6
                                      let q8 := Real.log q2
                                      let q9 := Tropic.Op.sub Mist.kit q8 (Real.log (ρ i))
                                      let q10 : (Tropic.Basis Mist.kit) := { base := 11, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => q4) (Tropic.fork Mist.kit 2 (fun h => Real.log
                                                                               (ρ i)) fun h => q7)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit q7 q4) fun h => q9) (Tropic.fork Mist.kit 6 (fun h => q8)
                                        fun h => Tropic.Op.sub Mist.kit q8 q7)) }
                                      have q11 := Tropic.spot_intro Mist.kit q10 2 (Real.log (ρ i)) 11 rfl rfl
                                      have q12 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q10 3 q7 11 rfl rfl) _ _ q11 (Mist.Rule.eq_log _ _ (hr i))
                                      have q13 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q10 4 _ 11 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q10 1 q4 11 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q10 3 q7 11 rfl rfl)
                                        (Tropic.Op.subRow Mist.kit q7 q4)
                                      have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q10 0 q5 11 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q10 1 q4 11 rfl rfl) _ _ q11 (Tropic.Op.subRow Mist.kit (Real.log (ρ i)) q4)
                                      have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
                                      have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q10 5 q9 11 rfl rfl) _ _ q11 _ _ (Tropic.spot_intro Mist.kit q10 6 q8 11 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log (ρ i)))
                                      have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q10 7 _ 11 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q10 3 q7 11 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q10 6 q8 11 rfl rfl)
                                        (Tropic.Op.subRow Mist.kit q8 q7)
                                      have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q18
                                      have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q19
                                      let q22 := Tropic.Op.sub Mist.kit q2 q6
                                      let q32 := Tropic.Op.sub Mist.kit (ρ i) q3
                                      have q35 := fun (q31 : Tropic.Good Mist.kit true true q32) => have q33 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q32) (Tropic.Op.leSub Mist.kit (ρ i) q3) q31 :);
                                        (Iff.mp (Tropic.Op.ltNot Mist.kit q3 (ρ i)) (hy i) q33 :)
                                      have q36 := Mist.Rule.bridge_pn (ρ i) q3 false q35 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
                                      have q42 := fun (q40 : Tropic.Good Mist.kit true true q6) => Mist.Rule.bridge_pn (ρ i) q3 false q35 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (@Iff.mp _ _ (@Mist.Rule.eq_sign q6 _ _ (hr i)) q40)
                                      have q55 := fun (q1 : ¬q2 ≤ ρ i) => have q26 := (fun (q24 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 (ρ i))) => have q25 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
                                        (Tropic.Op.sub Mist.kit q2 (ρ i))) (Tropic.Op.leSub Mist.kit q2 (ρ i)) q24 :); (q1 q25 :) :); have q27 := (Mist.Rule.bridge_pn q2 (ρ i) false q26 (@Iff.mp _ _ (@Mist.Rule.eq_sign q6 _ _ (hr i))
                                        (@And.left _ _ (@Mist.Abs.basic _ _ _ _))) :); have q38 := (fun (q16 : ¬DFunLike.coe (World.v w) (x i) ≤ DFunLike.coe (World.v w) (y i - x i)) => have q21 := (Tropic.Op.orElim _ _ (@And.left _ _
                                        (@And.right _ _ (@Mist.Ultra.sub _ _ _ _ _ qi1))) q16 :); have q23 := (@Iff.mp _ (Tropic.Good Mist.kit false false q22) (Tropic.Op.eqSub Mist.kit q2 q6) q21 :);
                                        have q28 := (Mist.Rule.bridge_lr q2 q6 false (Tropic.Step.of_zero _ _ true q23) q27 :); have q29 := (Tropic.Lin.ofGood _ _ true q9 true _ _ (@Tropic.spot_intro _ q10 7 _ 11 rfl rfl) q28 :);
                                        have q30 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q29 :); (Tropic.Lin.finish Mist.kit q10 true q9 true (Tropic.Pack.spot
                                        (Nat.pow 11 5)) (Tropic.spot_intro Mist.kit q10 5 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
                                        (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) q30 0 (@Tropic.checked _ q10 _ 11 rfl rfl) (Mist.Rule.bridge_s q2 (ρ i) false q26 q36) :) :); have q39 := (@Iff.mp _
                                        (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q3)) (Tropic.Op.leSub Mist.kit q6 q3) (Classical.byContradiction q38) :); have q43 := (Tropic.Lin.ofGood _ _ true q5 true _ _
                                        (@Tropic.spot_intro _ q10 4 _ 11 rfl rfl) (Mist.Rule.bridge_lr q6 q3 false q39 q42) :); have q44 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q15) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 11 4))) q43 :); have q50 := (fun (q45 : DFunLike.coe (World.v w) (y i) ≤ DFunLike.coe (World.v w) (x i)) => have q46 := (@Iff.mp _ (Tropic.Good Mist.kit true true q22)
                                        (Tropic.Op.leSub Mist.kit q2 q6) q45 :); have q47 := (Tropic.Lin.ofGood _ _ true q9 true _ _ (@Tropic.spot_intro _ q10 7 _ 11 rfl rfl) (Mist.Rule.bridge_lr q2 q6 false q46 q27) :);
                                        have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q47 :); (Tropic.Lin.finish Mist.kit q10 true q9 true (Tropic.Pack.spot
                                        (Nat.pow 11 5)) (Tropic.spot_intro Mist.kit q10 5 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
                                        (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) q48 0 (@Tropic.checked _ q10 _ 11 rfl rfl) (Mist.Rule.bridge_s q2 (ρ i) false q26 q36) :) :); have q51 := (Tropic.Op.orElim _ _ (@And.right _ _
                                        (@And.right _ _ (@Mist.Ultra.sub _ _ _ _ _ qi1))) q50 :); have q52 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 q2)) (Tropic.Op.eqSub Mist.kit q3 q2) q51 :);
                                        have q53 := (Mist.Rule.bridge_np q3 q2 false (Tropic.Step.of_zero _ _ false q52) q27 :);
                                        (Tropic.Lin.finish Mist.kit q10 true q5 true (Tropic.Pack.spot (Nat.pow 11 0)) (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 11 3)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) q44 0 (@Tropic.checked _ q10 _ 11 rfl rfl) (Mist.Rule.bridge_s (ρ i) q3 false q35 q53) :)
                                      exact Classical.byContradiction q55)
  obtain ⟨i, -, hmax⟩ := Finset.univ.exists_max_image
    (fun i => w.v (y i - x i) / ρ i) ⟨j, Finset.mem_univ _⟩
  let d := w.v (y i - x i) / ρ i
  have hd : 0 ≤ d := div_nonneg (w.v.nonneg _) (H.pos i).le
  have h k : w.v (y k - x k) ≤ ρ k * d :=
    (div_le_iff₀' (H.pos k)).mp (hmax k (Finset.mem_univ _))
  have he := H.lip hy' hx hd h i
  have hlead : w.v (y i ^ n i - x i ^ n i) = w.v c * d := by
    have hi : x i ≠ 0 := fun hi =>
      (H.pos i).ne (((w.v.eq_zero.mpr hi).symm).trans (hr i))
    have ha : w.v (y i / x i - 1) < 1 := by
      rw [div_sub_one hi]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := DFunLike.coe (World.v w) ((y i - x i) / x i)
       let q3 := Tropic.Step.one Mist.kit
       let q4 := Real.log q2
       let q5 := DFunLike.coe (World.v w) (x i)
       let q6 := DFunLike.coe (World.v w) (y i - x i)
       let q7 := Real.log q6
       let q8 := Tropic.Op.sub Mist.kit (Real.log (ρ i)) q7
       let q9 := Tropic.Op.inv Mist.kit q5
       let q10 := Tropic.Op.div Mist.kit q6 q5
       let q11 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q9)) (Real.log q10)
       let q12 : (Tropic.Basis Mist.kit) := { base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) q4) (Tropic.fork Mist.kit 1 (fun h => q4) fun h =>
                                                Real.log q3)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Real.log (ρ i)) fun h => q8))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q7)
         (Tropic.fork Mist.kit 7 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit q7 (Real.log q9)) (Tropic.fork Mist.kit 10 (fun h => q11) fun h => Real.log q10))) }
       have q13 := Tropic.spot_intro Mist.kit q12 3 (Real.log q5) 25 rfl rfl
       have q14 := Tropic.spot_intro Mist.kit q12 4 (Real.log (ρ i)) 25 rfl rfl
       have q15 := Tropic.Lin.req _ _ _ _ q13 _ _ q14 (Mist.Rule.eq_log _ _ (hr i))
       have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q12 5 q8 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 6 q7 25 rfl rfl) _ _ q14 (Tropic.Op.subRow Mist.kit (Real.log (ρ i)) q7)
       have q17 := Tropic.Lin.rzNeg Mist.kit q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) q16
       have q18 := Tropic.spot_intro Mist.kit q12 2 (Real.log q3) 25 rfl rfl
       have q19 := Tropic.spot_intro Mist.kit q12 0 (Tropic.Op.sub Mist.kit (Real.log q3) q4) 25 rfl rfl
       have q20 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro Mist.kit q12 1 q4 25 rfl rfl) _ _ q18 (Tropic.Op.subRow Mist.kit (Real.log q3) q4)
       have q21 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q17)
       have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q12 _ (@Tropic.Lin.radd _ q12 _ _ (@Tropic.spot_intro _ q12 7 _ 25 rfl rfl) _ _ q13 _ _ (@Tropic.spot_intro _ q12 8 _ 25 rfl rfl) (@Mist.Rule.log_inv q5))) _
         (@Tropic.Lin.radd _ q12 q7 _ (Tropic.spot_intro Mist.kit q12 6 q7 25 rfl rfl) _ _ (@Tropic.spot_intro _ q12 7 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q12 9 _ 25 rfl rfl) rfl)
       have q23 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q12 q4 _ (Tropic.spot_intro Mist.kit q12 1 q4 25 rfl rfl) _ _ (@Tropic.spot_intro _ q12 11 _ 25 rfl rfl) (@Mist.Rule.eq_log q2 q10 (@Mist.Abs.div _ _ _ _ _)))
       have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q12 _ (@Tropic.Lin.radd _ q12 q11 _ (@Tropic.spot_intro _ q12 10 q11 25 rfl rfl) _ _ (@Tropic.spot_intro _ q12 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q12 9 _ 25 rfl rfl)
         (@Tropic.Op.subRow _ _ _))) _ q23
       have q25 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q24)
       have q26 := Tropic.spot_intro Mist.kit q12 8 (Tropic.Step.zero Mist.kit) 25 rfl rfl
       have q27 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
       have q28 := Tropic.Lin.ofGood Mist.kit q12 true q8 true (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 25 8)) q26 q27
       have q29 := Tropic.Lin.plus Mist.kit q12 true q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5))
         (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7))
         (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))))
         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))))) (Tropic.Lin.ofZero _ _ true q8 _ q25) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q28
       have q30 := Tropic.Step.of_zero Mist.kit (Real.log q3) false Real.log_one
       have q37 := @Mist.Abs.div ℂ Complex.instField (World.v w) (y i - x i) (x i)
       have q38 := Tropic.Step.inv_good Mist.kit q5 q9 rfl true false
       have q39 := Iff.mpr q38 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
       let q46 := Tropic.Op.sub Mist.kit (ρ i) q6
       have q49 := fun (q45 : Tropic.Good Mist.kit true true q46) => have q47 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q46) (Tropic.Op.leSub Mist.kit (ρ i) q6) q45 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q6 (ρ i)) (hy i) q47 :)
       have q50 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (y i - x i)
       have q51 := Tropic.Step.inv_good Mist.kit q5 q9 rfl true true
       have q54 := fun (q44 : Tropic.Good Mist.kit false false q9) => have q52 := (@Iff.mp (Tropic.Good Mist.kit true true q5) (Tropic.Good Mist.kit true true (ρ i)) (Mist.Rule.eq_sign _ _ true (hr i)) (Iff.mp q51
         (Tropic.Step.of_zero _ _ true q44)) :); (Mist.Rule.bridge_pn (ρ i) q6 false q49 (And.left q50) q52 :)
       have q66 := fun (q1 : ¬q2 < 1) => have q33 := (fun (q31 : ¬Tropic.Op.le Mist.kit q3 q2) => have q32 := (@Iff.mpr (q2 < 1) _ (Tropic.Op.ltNot Mist.kit q2 q3) q31 :); (q1 q32 :) :); have q34 := (@Iff.mp _
         (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q2)) (Tropic.Op.leSub Mist.kit q3 q2) (Classical.byContradiction q33) :); have q35 := (Mist.Rule.bridge_lr q3 q2 false q34 (Tropic.Step.pos_one Mist.kit) :);
         have q43 := (fun (q36 : Tropic.Good Mist.kit false false q6) => have q40 := (Tropic.Step.prod_sign _ _ _ q10 (Tropic.Op.divRow Mist.kit q6 q5) _ _ (Tropic.Step.of_zero Mist.kit q6 true q36) q39 :); have q41 := (@Iff.mpr
         (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q37) q40 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q3 q2 true q34 q41) :) :);
         have q55 := (Tropic.Step.prod_nz Mist.kit q6 q9 q10 (Tropic.Op.divRow Mist.kit q6 q5) q43 q54 :); have q56 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q6 q5) q55 :);
         have q57 := (Tropic.Lin.ofGood Mist.kit q12 true q8 false q11 (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.spot_intro Mist.kit q12 10 q11 25 rfl rfl) (Tropic.Step.of_zero Mist.kit q11 false q56) :);
         have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Lin.ofGood _ _ true q8 true _ _ q19 q35) (Tropic.Pack.spot (Nat.pow 25 10)) q57 :); have q59 := (Tropic.Lin.plus Mist.kit q12 true q8
         (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q18 q30) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.spot (Nat.pow 25 10))) q58 :); have q64 := (fun
         (q60 : Tropic.Good Mist.kit true true q6) => have q61 := (Tropic.Step.prod_sign _ _ _ q10 (Tropic.Op.divRow Mist.kit q6 q5) _ _ q60 q39 :); have q62 := (@Iff.mpr (Tropic.Good Mist.kit true true q2)
         (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q37) q61 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q3 q2 true q34 q62) :) :);
         (Tropic.Lin.finish Mist.kit q12 true q8 true (Tropic.Pack.spot (Nat.pow 25 5)) (@Tropic.spot_intro _ _ 5 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
            (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot
            (Nat.pow 25 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))))) (Tropic.Pack.plus
            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))) (Tropic.Pack.plus
            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
            (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap
            (Tropic.Pack.spot (Nat.pow 25 11)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))
            (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q59) 0 (@Tropic.checked _ q12 _ 25 rfl rfl) (Mist.Rule.bridge_s (ρ i) q6 false q49 q64) :)
       exact Classical.byContradiction q66)
    have hd' := pow_distance (H.positive i) (H.unit i) ha (y := 1) (by simp)
    rw [div_pow, one_pow, div_sub_one (pow_ne_zero _ hi), div_sub_one hi,
      map_div₀, map_div₀, map_pow, hr, H.scale] at hd'
    exact (div_eq_iff (H.cpos.ne')).mp hd' |>.trans (mul_comm ..)
  rw [show error n c f i y - error n c f i x =
      f i y - (y i ^ n i - x i ^ n i) by
        rw [error, error, hz]
        ring] at he
  use i
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := DFunLike.coe (World.v w) c
   let q3 := DFunLike.coe (World.v w) (y j - x j)
   let q4 := DFunLike.coe (World.v w) (f i y)
   have q6 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (ρ j)
   have q8 := fun (q5 : Tropic.Good Mist.kit false false (ρ j)) => @Iff.mp (0 < ρ j) (¬Tropic.Good Mist.kit true true (ρ j)) q6 (pos H j) (Tropic.Step.of_zero Mist.kit (ρ j) true q5)
   let q11 := y i ^ n i - x i ^ n i
   let q12 : ℝ := Tropic.Op.mul Mist.kit q2 q3
   let q13 := Real.log q12
   let q14 : ℝ := Tropic.Op.mul Mist.kit (ρ j) q4
   let q15 : ℝ := Tropic.Op.sub Mist.kit q13 (Real.log q14)
   let q16 := DFunLike.coe (World.v w) (y i - x i)
   let q17 : ℝ := Tropic.Op.div Mist.kit q16 (ρ i)
   let q18 : ℝ := Tropic.Op.mul Mist.kit q2 q17
   let q19 := DFunLike.coe (World.v w) q11
   let q20 : ℝ := Tropic.Op.mul Mist.kit (ρ j) q17
   let q21 : ℝ := Tropic.Op.mul Mist.kit B q17
   let q22 := DFunLike.coe (World.v w) (f i y - q11)
   let q23 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log B)
   let q24 : (Tropic.Basis Mist.kit) := { base := 43, env := Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h =>
                                            Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q13)
                                            fun h => q13) (Tropic.fork Mist.kit 5 (fun h => Real.log (ρ j)) fun h => Real.log q4))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log (ρ j))
                                            (Real.log q4)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (ρ j)) (Real.log q4)) (Real.log q14)) fun h => Real.log q14)) (Tropic.fork Mist.kit 11
                                            (Tropic.fork Mist.kit 10 (fun h => q15) fun h => Real.log q17) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q17)) fun h => Tropic.Op.sub Mist.kit
                                            (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q17)) (Real.log q18))))) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 14 (fun h => Real.log q18) (Tropic.fork Mist.kit 15
     (fun h => Real.log q19) fun h => Tropic.Op.add Mist.kit (Real.log (ρ j)) (Real.log q17))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (ρ j)) (Real.log q17))
     (Real.log q20)) fun h => Real.log q20) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q20)) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q19)))) (Tropic.fork Mist.kit 24
     (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 21 (fun h => Real.log B) fun h => Tropic.Op.add Mist.kit (Real.log B) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log B)
     (Real.log q17)) (Real.log q21)) fun h => Real.log q21)) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q21)) fun h => Real.log q22) (Tropic.fork Mist.kit 27 (fun h => q23)
     fun h => Tropic.Op.sub Mist.kit (Real.log q19) (Real.log q22))))) }
   have q25 := Tropic.spot_intro Mist.kit q24 21 (Real.log B) 43 rfl rfl
   have q26 := Tropic.spot_intro Mist.kit q24 11 (Real.log q17) 43 rfl rfl
   have q27 := Tropic.spot_intro Mist.kit q24 22 (Tropic.Op.add Mist.kit (Real.log B) (Real.log q17)) 43 rfl rfl
   have q28 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log B) (Real.log q17))
   have q29 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q24 _ _ (@Tropic.spot_intro _ q24 23 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ q24 24 _ 43 rfl rfl) _ _ q27 (@Tropic.Op.subRow _ _ _))
   have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q25 _ _ q26 _ _ q27 q28) _ q29
   have q31 := Tropic.spot_intro Mist.kit q24 25 (Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q21)) 43 rfl rfl
   have q32 := Tropic.spot_intro Mist.kit q24 24 (Real.log q21) 43 rfl rfl
   have q33 := Tropic.spot_intro Mist.kit q24 26 (Real.log q22) 43 rfl rfl
   have q34 := Tropic.Op.subRow Mist.kit (Real.log q22) (Real.log q21)
   have q35 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q24 _ _ (@Tropic.spot_intro _ q24 0 _ 43 rfl rfl) _ _ q26 _ _ (@Tropic.spot_intro _ q24 12 _ 43 rfl rfl) rfl)
   have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q31 _ _ q32 _ _ q33 q34) _ q35
   have q37 := Tropic.spot_intro Mist.kit q24 0 (Real.log q2) 43 rfl rfl
   have q38 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log B)
   have q39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q24 27 q23 43 rfl rfl) _ _ q25 _ _ q37 q38
   have q40 := Tropic.spot_intro Mist.kit q24 28 (Tropic.Op.sub Mist.kit (Real.log q19) (Real.log q22)) 43 rfl rfl
   have q41 := Tropic.spot_intro Mist.kit q24 15 (Real.log q19) 43 rfl rfl
   have q42 := Tropic.Op.subRow Mist.kit (Real.log q19) (Real.log q22)
   have q43 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q39) _ (Tropic.Lin.radd _ _ _ _ q40 _ _ q33 _ _ q41 q42)
   have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q24 _ (@Tropic.Lin.radd _ q24 _ _ (@Tropic.spot_intro _ q24 13 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ q24 14 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ q24 12 _ 43 rfl rfl)
     (@Tropic.Op.subRow _ _ _)) _ (@Tropic.Lin.req _ q24 _ _ (@Tropic.spot_intro _ q24 15 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ q24 14 _ 43 rfl rfl) (@Mist.Rule.eq_log q19 q18 hlead))) _ q43
   have q45 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q30 _ q36) _ q44
   have q51 := fun (q48 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 B)) => have q49 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 B)) (Tropic.Op.leSub Mist.kit q2 B) q48 :);
     (Iff.mp (Tropic.Op.ltNot Mist.kit B q2) (small H) q49 :)
   have q53 := fun (q47 : Tropic.Good Mist.kit false false q2) => Mist.Rule.bridge_pn q2 B false q51 (nonneg H) (Tropic.Step.of_zero Mist.kit q2 true q47)
   have q60 := fun (q58 : ¬Tropic.Good Mist.kit true false (ρ j)) => @Iff.mp (0 < ρ j) (¬Tropic.Good Mist.kit true true (ρ j)) q6 (pos H j) (Tropic.Step.sign_cover _ _ q58)
   have q61 := Tropic.Step.prod_sign _ _ q4 q14 rfl _ false (Classical.byContradiction q60) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q62 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q20)) (Tropic.Op.leSub Mist.kit q3 q20) (h j)
   have q63 := Tropic.Step.inv_good Mist.kit (ρ i) (Tropic.Op.inv Mist.kit (ρ i)) rfl true false
   have q65 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (y i - x i)
   have q66 := Tropic.Step.inv_good Mist.kit (ρ i) (Tropic.Op.inv Mist.kit (ρ i)) rfl true true
   have q83 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q22 q21)) (Tropic.Op.leSub Mist.kit q22 q21) he
   have q87 := @Iff.mp (Tropic.Good Mist.kit true false q19) (Tropic.Good Mist.kit true false q18) (Mist.Rule.eq_sign _ _ false hlead) (@And.left _ _ (@Mist.Abs.basic _ _ _ q11))
   have q99 := Tropic.spot_intro Mist.kit q24 13 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q17)) (Real.log q18)) 43 rfl rfl
   have q123 := Tropic.spot_intro Mist.kit q24 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q13) 43 rfl rfl
   have q124 := Tropic.spot_intro Mist.kit q24 2 (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) 43 rfl rfl
   have q125 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q13
   have q126 := Tropic.Lin.radd _ _ _ _ q123 _ _ (Tropic.spot_intro Mist.kit q24 4 q13 43 rfl rfl) _ _ q124 q125
   have q127 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q24 _ _ (@Tropic.spot_intro _ q24 5 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ q24 6 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ q24 7 _ 43 rfl rfl) rfl)
   have q128 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q126) _ q127
   have q129 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q24 _ _ q37 _ _ (@Tropic.spot_intro _ q24 1 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ q24 2 _ 43 rfl rfl) rfl) _ q128
   have q130 := Tropic.spot_intro Mist.kit q24 9 (Real.log q14) 43 rfl rfl
   have q131 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q24 10 q15 43 rfl rfl) _ _ q130 _ _ (Tropic.spot_intro Mist.kit q24 4 q13 43 rfl rfl) (Tropic.Op.subRow Mist.kit q13 (Real.log q14))
   have q132 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q131) _ q35
   have q133 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q24 _ _ (@Tropic.spot_intro _ q24 8 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ q24 9 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ q24 7 _ 43 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ q132
   have q134 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q24 _ _ q99 _ _ (@Tropic.spot_intro _ q24 14 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ q24 12 _ 43 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ (@Tropic.Lin.rzPlus _ q24 _
     (@Tropic.Lin.req _ q24 _ _ q41 _ _ (@Tropic.spot_intro _ q24 14 _ 43 rfl rfl) (@Mist.Rule.eq_log q19 q18 hlead)) _ (@Tropic.Lin.radd _ q24 _ _ (@Tropic.spot_intro _ q24 5 _ 43 rfl rfl) _ _ q26 _ _
     (@Tropic.spot_intro _ q24 16 _ 43 rfl rfl) rfl))
   have q135 := Tropic.spot_intro Mist.kit q24 1 (Real.log q3) 43 rfl rfl
   have q136 := Tropic.spot_intro Mist.kit q24 19 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q20)) 43 rfl rfl
   have q137 := Tropic.spot_intro Mist.kit q24 18 (Real.log q20) 43 rfl rfl
   have q138 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q20)
   have q139 := Tropic.Lin.radd _ _ _ _ q136 _ _ q137 _ _ q135 q138
   have q140 := Tropic.spot_intro Mist.kit q24 6 (Real.log q4) 43 rfl rfl
   have q141 := Tropic.spot_intro Mist.kit q24 20 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q19)) 43 rfl rfl
   have q142 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q19)
   have q143 := Tropic.Lin.radd _ _ _ _ q141 _ _ q41 _ _ q140 q142
   have q144 := Tropic.Lin.rzPlus _ _ _ q139 _ (Tropic.Lin.rzNeg _ _ _ q143)
   have q145 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q24 _ (@Tropic.Lin.radd _ q24 _ _ (@Tropic.spot_intro _ q24 17 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ q24 18 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ q24 16 _ 43 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ q144
   have q146 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q129 _ q133) _ (Tropic.Lin.rzPlus _ _ _ q134 _ q145)
   have q152 := Tropic.spot_intro Mist.kit q24 8 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (ρ j)) (Real.log q4)) (Real.log q14)) 43 rfl rfl
   have q157 := Tropic.spot_intro Mist.kit q24 17 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (ρ j)) (Real.log q17)) (Real.log q20)) 43 rfl rfl
   have q174 := fun (q1 : ¬q2 * q3 ≤ ρ j * q4) => have q57 := (fun (q55 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 q14)) => have q56 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 q14))
     (Tropic.Op.leSub Mist.kit q12 q14) q55 :); (q1 q56 :) :); have q70 := (fun (q64 : ¬Tropic.Good Mist.kit true false (ρ i)) => have q67 := (Tropic.Step.prod_sign Mist.kit q16 (Tropic.Op.inv Mist.kit (ρ i)) q17
     (Tropic.Op.divRow Mist.kit q16 (ρ i)) false true (And.left q65) (Iff.mpr q66 (Tropic.Step.sign_cover _ _ q64)) :); have q68 := (Tropic.Step.prod_sign _ _ _ q20 rfl _ true (Classical.byContradiction q60) q67 :);
     have q69 := (Tropic.Step.prod_sign Mist.kit q2 q3 q12 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ c)) (Mist.Rule.bridge_nn q3 q20 true q62 q68) :); (Mist.Rule.bridge_pn q12 q14 false q57 q61 q69 :) :); have q74 := (fun
     (q54 : Tropic.Good Mist.kit false false q16) => have q71 := (Tropic.Step.prod_sign _ _ _ q17 (Tropic.Op.divRow Mist.kit q16 (ρ i)) _ _ (Tropic.Step.of_zero Mist.kit q16 true q54) (Iff.mpr q63 (Classical.byContradiction q70)) :);
     have q72 := (Tropic.Step.prod_sign _ _ _ q20 rfl _ true (Classical.byContradiction q60) q71 :); have q73 := (Tropic.Step.prod_sign Mist.kit q2 q3 q12 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ c))
     (Mist.Rule.bridge_nn q3 q20 true q62 q72) :); (Mist.Rule.bridge_pn q12 q14 false q57 q61 q73 :) :); have q80 := (fun (q75 : Tropic.Good Mist.kit false false (Tropic.Op.inv Mist.kit (ρ i))) => have q76 := (Tropic.Step.of_zero Mist.kit
     (ρ i) true (@Iff.mp _ _ (@Tropic.Step.inv_good _ _ _ rfl _ _) q75) :); have q77 := (Tropic.Step.prod_sign Mist.kit q16 (Tropic.Op.inv Mist.kit (ρ i)) q17 (Tropic.Op.divRow Mist.kit q16 (ρ i)) false true (And.left q65)
     (Iff.mpr q66 q76) :); have q78 := (Tropic.Step.prod_sign _ _ _ q20 rfl _ true (Classical.byContradiction q60) q77 :); have q79 := (Tropic.Step.prod_sign Mist.kit q2 q3 q12 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ c))
     (Mist.Rule.bridge_nn q3 q20 true q62 q78) :); (Mist.Rule.bridge_pn q12 q14 false q57 q61 q79 :) :); have q81 := (Tropic.Step.prod_nz Mist.kit q16 (Tropic.Op.inv Mist.kit (ρ i)) q17 (Tropic.Op.divRow Mist.kit q16 (ρ i)) q74 q80 :);
     have q100 := (Tropic.Step.prod_nz Mist.kit q2 q17 q18 rfl q53 q81 :); have q101 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q17)) (Real.log q18)) true
     (Mist.Rule.log_mul _ _ _ rfl q100) :); have q105 := (fun (q102 : Tropic.Good Mist.kit true true q19) => have q103 := (Tropic.Step.sign_zero _ _ q87 (@Iff.mp _ _ (Mist.Rule.eq_sign _ _ true hlead) q102) :);
     (Tropic.Step.prod_nz Mist.kit q2 q17 q18 rfl q53 q81 q103 :) :); have q116 := (fun (q10 : DFunLike.coe (World.v w) q11 ≤ DFunLike.coe (World.v w) (f i y - q11)) => have q84 := (@Iff.mp _ (Tropic.Good Mist.kit true true
     (Tropic.Op.sub Mist.kit q19 q22)) (Tropic.Op.leSub Mist.kit q19 q22) q10 :); have q89 := (fun (q46 : Tropic.Good Mist.kit false false B) => have q82 := (Tropic.Step.prod_sign Mist.kit B q17 q21 (@Eq.refl ℝ q21) true false
     (Tropic.Step.of_zero Mist.kit B true q46) hd :); have q85 := (Mist.Rule.bridge_nn q19 q22 true q84 (Mist.Rule.bridge_nn q22 q21 true q83 q82) :); have q86 := (@Iff.mp (Tropic.Good Mist.kit true true q19)
     (Tropic.Good Mist.kit true true q18) (Mist.Rule.eq_sign _ _ true hlead) q85 :); (Tropic.Step.prod_nz Mist.kit q2 q17 q18 rfl q53 q81 (Tropic.Step.sign_zero _ _ q87 q86) :) :);
     have q90 := (Tropic.Step.prod_nz Mist.kit B q17 q21 rfl q89 q81 :); have q91 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log B) (Real.log q17)) (Real.log q21)) false
     (Mist.Rule.log_mul _ _ _ rfl q90) :); have q92 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro _ q24 23 _ 43 rfl rfl) q91 :); have q93 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q45) (Tropic.Pack.spot
     (Nat.pow 43 23)) q92 :); have q97 := (fun (q94 : Tropic.Good Mist.kit true true q22) => have q95 := (Tropic.Step.sign_zero _ _ q87 (@Iff.mp _ _ (Mist.Rule.eq_sign _ _ true hlead) (@Mist.Rule.bridge_nn q19 q22 _ q84 q94)) :);
     (Tropic.Step.prod_nz Mist.kit q2 q17 q18 rfl q53 q81 q95 :) :); have q98 := (Tropic.Lin.ofGood _ _ true q23 true _ _ q31 (Mist.Rule.bridge_lr q22 q21 false q83 q97) :); have q106 := (Tropic.Lin.ofGood _ _ true q23 true _ _ q40
     (Mist.Rule.bridge_lr q19 q22 false q84 q105) :); have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q99 q101) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 28))) q106 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 25))) q98 _ q107 :); have q114 := (fun (q109 : Tropic.Good Mist.kit true true B) =>
     have q110 := (Tropic.Step.prod_sign Mist.kit B q17 q21 (@Eq.refl ℝ q21) true false q109 hd :); have q111 := (Mist.Rule.bridge_nn q19 q22 true q84 (Mist.Rule.bridge_nn q22 q21 true q83 q110) :); have q112 := (@Iff.mp
     (Tropic.Good Mist.kit true true q19) (Tropic.Good Mist.kit true true q18) (Mist.Rule.eq_sign _ _ true hlead) q111 :); (Tropic.Step.prod_nz Mist.kit q2 q17 q18 rfl q53 q81 (Tropic.Step.sign_zero _ _ q87 q112) :) :);
     (Tropic.Lin.finish Mist.kit q24 true q23 true (Tropic.Pack.spot (Nat.pow 43 27)) (@Tropic.spot_intro _ _ 27 _ 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 21)) (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 23))
     (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 25)) (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 26)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 27)) (Tropic.Pack.spot (Nat.pow 43 21))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 28)) (Tropic.Pack.spot (Nat.pow 43 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))))))) (Tropic.Pack.spot
     (Nat.pow 43 23))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 25))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 28))))))
     (Tropic.Lin.plus _ _ _ _ _ q93 _ q108) 0 (@Tropic.checked _ q24 _ 43 rfl rfl) (Mist.Rule.bridge_s q2 B false q51 q114) :) :); have q117 := (Tropic.Op.orElim _ _ (@And.left _ _ (@And.right _ _ (@Mist.Ultra.sub _ _ _ _ _ qi1))) q116 :);
     have q118 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q4 q19)) (Tropic.Op.eqSub Mist.kit q4 q19) q117 :); have q120 := (fun (q9 : Tropic.Good Mist.kit false false q4) => Mist.Rule.bridge_np q4 q19 false
     (Tropic.Step.of_zero _ _ false q118) q105 (Tropic.Step.of_zero Mist.kit q4 true q9) :); have q149 := (fun (q147 : Tropic.Good Mist.kit false false q3) => have q148 := (Tropic.Step.prod_sign _ q2 _ q12 rfl false _ (@And.left _ _
     (@Mist.Abs.basic _ _ _ c)) (Tropic.Step.of_zero Mist.kit q3 true q147) :); (Mist.Rule.bridge_pn q12 q14 false q57 q61 q148 :) :); have q150 := (Tropic.Step.prod_nz Mist.kit q2 q3 q12 rfl q53 q149 :);
     have q151 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q13) false (Mist.Rule.log_mul _ _ _ rfl q150) :); have q153 := (Tropic.Step.prod_nz Mist.kit
     (ρ j) q4 q14 rfl q8 q120 :); have q154 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (ρ j)) (Real.log q4)) (Real.log q14)) true (Mist.Rule.log_mul _ _ _ rfl q153) :);
     have q155 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q123 q151) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q152 q154) :);
     have q156 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q146) _ q155 :); have q158 := (Tropic.Step.prod_nz Mist.kit (ρ j) q17 q20 rfl q8 q81 :); have q159 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log (ρ j)) (Real.log q17)) (Real.log q20)) false (Mist.Rule.log_mul _ _ _ rfl q158) :); have q160 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13)))
     (@Tropic.Lin.ofGood _ q24 _ q15 _ _ _ q99 q101) (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q157 q159) :); have q163 := (fun (q161 : Tropic.Good Mist.kit true true q3) =>
     have q162 := (Tropic.Step.prod_sign _ q2 _ q12 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ c)) q161 :); (Mist.Rule.bridge_pn q12 q14 false q57 q61 q162 :) :); have q164 := (Tropic.Lin.ofGood _ _ true q15 true _ _ q136
     (Mist.Rule.bridge_lr q3 q20 false q62 q163) :); have q165 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q19)) false (Mist.Rule.bridge_eq _ _ q118) :); have q166 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 19))) q164 (Tropic.Pack.spot (Nat.pow 43 20)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q141 q165) :); have q167 := (Tropic.Lin.plus _ _ _ _ _ q156 _ (Tropic.Lin.plus _ _ _ _ _ q160 _ q166) :);
     have q169 := (fun (q122 : ¬Tropic.Good Mist.kit true true q15) => Tropic.Lin.finish Mist.kit q24 true q15 true (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.spot_intro Mist.kit q24 10 q15 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.spot (Nat.pow 43 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.spot
     (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 16)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Pack.spot (Nat.pow 43 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 19)) (Tropic.Pack.spot (Nat.pow 43 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 20)) (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.spot (Nat.pow 43 17))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.spot
     (Nat.pow 43 20))))) q167 0 (@Tropic.checked _ q24 _ 43 rfl rfl) q122 :); have q171 := (fun (q121 : ¬Tropic.Good Mist.kit true true q14) => Mist.Rule.bridge_s _ _ false q57 q121 (Classical.byContradiction q169) :);
     have q172 := (Tropic.Step.sign_zero _ _ q61 (Classical.byContradiction q171) :); (Tropic.Step.prod_nz Mist.kit (ρ j) q4 q14 rfl q8 q120 q172 :)
   exact Classical.byContradiction q174)

omit H in
/-- A change of variables on the polydisc: dividing the components by
units with Lipschitz constant strictly below one (in scaled coordinates)
gives a bijection. -/
private theorem change_variables
    (U : (ι → ℂ) → ι → ℂ)
    (hU : ∀ x, (∀ i, w.v (x i) ≤ ρ i) → ∀ i, w.v (U x i) = 1)
    {K : ℝ} (hK : 0 ≤ K) (hK' : K < 1)
    (hlip : ∀ x y, (∀ i, w.v (x i) ≤ ρ i) → (∀ i, w.v (y i) ≤ ρ i) →
      ∀ d, 0 ≤ d → (∀ i, w.v (x i - y i) ≤ ρ i * d) → ∀ i, w.v (U x i - U y i) ≤ K * d) :
    Set.BijOn (fun x i => x i / U x i)
      {x | ∀ i, w.v (x i) ≤ ρ i} {x | ∀ i, w.v (x i) ≤ ρ i} := by
  let D : Set (ι → ℂ) := {x | ∀ i, w.v (x i) ≤ ρ i}
  let g (x : ι → ℂ) i := x i / U x i
  have maps : Set.MapsTo g D D := by
    intro x hx i
    unfold g
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := DFunLike.coe (World.v w) (x i / U x i)
     have q3 := Mist.Rule.eq_log _ (Tropic.Step.one Mist.kit) (hU _ hx i)
     let q4 := Real.log q2
     let q5 := Tropic.Op.sub Mist.kit q4 (Real.log (ρ i))
     let q6 := DFunLike.coe (World.v w) (x i)
     let q7 := Real.log q6
     let q8 := DFunLike.coe (World.v w) (U x i)
     let q9 := Tropic.Op.inv Mist.kit q8
     let q10 := Tropic.Op.div Mist.kit q6 q8
     let q11 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q9)) (Real.log q10)
     let q12 : (Tropic.Basis Mist.kit) := { base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log (ρ i)) fun h => q4)) (Tropic.fork Mist.kit 3
                                              (fun h => Tropic.Op.sub Mist.kit q7 (Real.log (ρ i))) (Tropic.fork Mist.kit 4 (fun h => q7) fun h => Real.log q8))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log
       (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit q7 (Real.log q9)) (Tropic.fork Mist.kit 10 (fun h => q11)
       fun h => Real.log q10))) }
     have q13 := Tropic.spot_intro Mist.kit q12 5 (Real.log q8) 25 rfl rfl
     have q14 := Tropic.spot_intro Mist.kit q12 6 (Real.log (Tropic.Step.one Mist.kit)) 25 rfl rfl
     have q15 := Tropic.spot_intro Mist.kit q12 1 (Real.log (ρ i)) 25 rfl rfl
     have q16 := Tropic.spot_intro Mist.kit q12 3 (Tropic.Op.sub Mist.kit q7 (Real.log (ρ i))) 25 rfl rfl
     have q17 := Tropic.Lin.radd _ _ _ _ q16 _ _ q15 _ _ (Tropic.spot_intro Mist.kit q12 4 q7 25 rfl rfl) (Tropic.Op.subRow Mist.kit q7 (Real.log (ρ i)))
     have q18 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.req _ _ _ _ q13 _ _ q14 q3)
     have q19 := Tropic.Lin.radd Mist.kit q12 q5 (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.spot_intro Mist.kit q12 0 q5 25 rfl rfl) (Real.log (ρ i)) (Tropic.Pack.spot (Nat.pow 25 1)) q15 q4 (Tropic.Pack.spot (Nat.pow 25 2))
       (Tropic.spot_intro Mist.kit q12 2 q4 25 rfl rfl) (Tropic.Op.subRow Mist.kit q4 (Real.log (ρ i)))
     have q20 := Tropic.Lin.rzNeg Mist.kit q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) q19
     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q12 _ (@Tropic.Lin.radd _ q12 _ _ (@Tropic.spot_intro _ q12 7 _ 25 rfl rfl) _ _ q13 _ _ (@Tropic.spot_intro _ q12 8 _ 25 rfl rfl) (@Mist.Rule.log_inv q8))) _
       (@Tropic.Lin.radd _ q12 q7 _ (Tropic.spot_intro Mist.kit q12 4 q7 25 rfl rfl) _ _ (@Tropic.spot_intro _ q12 7 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q12 9 _ 25 rfl rfl) rfl)
     have q22 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q12 q4 _ (Tropic.spot_intro Mist.kit q12 2 q4 25 rfl rfl) _ _ (@Tropic.spot_intro _ q12 11 _ 25 rfl rfl) (@Mist.Rule.eq_log q2 q10 (@Mist.Abs.div _ _ _ _ _)))
     have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q12 _ (@Tropic.Lin.radd _ q12 q11 _ (@Tropic.spot_intro _ q12 10 q11 25 rfl rfl) _ _ (@Tropic.spot_intro _ q12 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q12 9 _ 25 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q22
     have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q20 _ q18) _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23)
     have q25 := Tropic.spot_intro Mist.kit q12 8 (Tropic.Step.zero Mist.kit) 25 rfl rfl
     have q26 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q27 := Tropic.Lin.ofGood Mist.kit q12 true q5 true (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 25 8)) q25 q26
     have q28 := Tropic.Lin.plus Mist.kit q12 true q5 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot
       (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))))) (Tropic.Lin.ofZero _ _ true q5 _ q24) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q27
     have q29 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 (ρ i))) (Tropic.Op.leSub Mist.kit q6 (ρ i)) (hx i)
     let q32 := Tropic.Op.sub Mist.kit q2 (ρ i)
     have q37 := fun (q35 : ¬Tropic.Good Mist.kit true false (ρ i)) => Mist.Rule.bridge_np q6 (ρ i) true q29 q35 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     have q38 := @Mist.Abs.div ℂ Complex.instField (World.v w) (x i) (U x i)
     have q39 := Tropic.Step.inv_good Mist.kit q8 q9 rfl true false
     have q40 := Iff.mpr q39 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     have q46 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one
     have q53 := Tropic.Step.inv_good Mist.kit q8 q9 rfl true true
     have q70 := fun (q1 : ¬q2 ≤ ρ i) => have q34 := (fun (q31 : Tropic.Good Mist.kit true true q32) => have q33 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q32) (Tropic.Op.leSub Mist.kit q2 (ρ i)) q31 :); (q1 q33 :) :); have q44 := (fun
       (q30 : Tropic.Good Mist.kit true true q6) => have q41 := (Tropic.Step.prod_sign _ _ _ q10 (Tropic.Op.divRow Mist.kit q6 q8) _ _ q30 q40 :); have q42 := (@Iff.mpr (Tropic.Good Mist.kit true true q2)
       (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q38) q41 :); (Mist.Rule.bridge_pn q2 (ρ i) false q34 (Classical.byContradiction q37) q42 :) :); have q45 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q16
       (Mist.Rule.bridge_lr q6 (ρ i) false q29 q44) :); have q51 := (fun (q47 : Tropic.Good Mist.kit false false q6) => have q48 := (Tropic.Step.prod_sign _ _ _ q10 (Tropic.Op.divRow Mist.kit q6 q8) _ _
       (Tropic.Step.of_zero Mist.kit q6 true q47) q40 :); have q49 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q38) q48 :); (Mist.Rule.bridge_pn q2 (ρ i) false q34
       (Classical.byContradiction q37) q49 :) :); have q58 := (fun (q52 : Tropic.Good Mist.kit false false q9) => have q54 := (Tropic.Step.of_zero Mist.kit q8 true (@Iff.mp _ _ (@Tropic.Step.inv_good _ q8 q9 rfl _ _) q52) :);
       have q55 := (Tropic.Step.prod_sign _ q6 _ q10 (Tropic.Op.divRow Mist.kit q6 q8) false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Iff.mpr q53 q54) :); have q56 := (@Iff.mpr (Tropic.Good Mist.kit true true q2)
       (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q38) q55 :); (Mist.Rule.bridge_pn q2 (ρ i) false q34 (Classical.byContradiction q37) q56 :) :); have q59 := (Tropic.Step.prod_nz Mist.kit q6 q9 q10
       (Tropic.Op.divRow Mist.kit q6 q8) q51 q58 :); have q60 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q6 q8) q59 :); have q61 := (Tropic.Lin.ofGood Mist.kit q12 true q5 false q11 (Tropic.Pack.spot (Nat.pow 25 10))
       (Tropic.spot_intro Mist.kit q12 10 q11 25 rfl rfl) (Tropic.Step.of_zero Mist.kit q11 false q60) :); have q62 := (Tropic.Lin.plus Mist.kit q12 true q5 (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q14 q46)
       (Tropic.Pack.spot (Nat.pow 25 10)) q61 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q45 _ q62 :); have q68 := (fun (q64 : Tropic.Good Mist.kit true true (ρ i)) =>
       have q65 := (Tropic.Step.prod_sign Mist.kit q6 q9 q10 (Tropic.Op.divRow Mist.kit q6 q8) true false (Mist.Rule.bridge_nn q6 (ρ i) true q29 q64) q40 :); have q66 := (@Iff.mpr (Tropic.Good Mist.kit true true q2)
       (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q38) q65 :); (Mist.Rule.bridge_pn q2 (ρ i) false q34 (Classical.byContradiction q37) q66 :) :);
       (Tropic.Lin.finish Mist.kit q12 true q5 true (Tropic.Pack.spot (Nat.pow 25 0)) (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3))
          (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 25 11)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6))
          (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q63) 0 (@Tropic.checked _ q12 _ 25 rfl rfl) (Mist.Rule.bridge_s q2 (ρ i) false q34 q68) :)
     exact Classical.byContradiction q70)
  suffices lift : ∀ y ∈ D, ∃! x, x ∈ D ∧ g x = y from
    ⟨maps, fun _ hx _ hx' he => (lift _ (maps hx')).unique ⟨hx, he⟩ ⟨hx', rfl⟩,
      fun y hy => (lift y hy).exists⟩
  intro y hy
  have inD {t} (ht : ∀ i, w.v (t i) ≤ 1) : y * t ∈ D := by
    intro i
    rw [Pi.mul_apply]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := DFunLike.coe (World.v w) (y i * t i)
     let q3 := Real.log q2
     let q4 := Tropic.Op.sub Mist.kit q3 (Real.log (ρ i))
     let q5 := DFunLike.coe (World.v w) (y i)
     let q6 := Real.log q5
     let q7 := DFunLike.coe (World.v w) (t i)
     let q8 := Real.log q7
     let q9 := Tropic.Step.one Mist.kit
     let q10 := Tropic.Op.mul Mist.kit q5 q7
     let q11 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 q8) (Real.log q10)
     let q12 : (Tropic.Basis Mist.kit) := { base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log (ρ i)) (Tropic.fork Mist.kit 2 (fun h => q3) (Tropic.fork Mist.kit 3
                                              (fun h => Tropic.Op.sub Mist.kit q6 (Real.log (ρ i))) fun h => q6))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit q8 (Real.log q9)) (Tropic.fork Mist.kit 6
       (fun h => Real.log q9) fun h => q8)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit q6 q8) (Tropic.fork Mist.kit 9 (fun h => q11) fun h => Real.log q10))) }
     have q13 := Tropic.spot_intro Mist.kit q12 1 (Real.log (ρ i)) 23 rfl rfl
     have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q12 0 q4 23 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro Mist.kit q12 2 q3 23 rfl rfl) (Tropic.Op.subRow Mist.kit q3 (Real.log (ρ i)))
     have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q12 3 _ 23 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro Mist.kit q12 4 q6 23 rfl rfl) (Tropic.Op.subRow Mist.kit q6 (Real.log (ρ i)))
     have q16 := Tropic.spot_intro Mist.kit q12 6 (Real.log q9) 23 rfl rfl
     have q17 := Tropic.spot_intro Mist.kit q12 5 (Tropic.Op.sub Mist.kit q8 (Real.log q9)) 23 rfl rfl
     have q18 := Tropic.Lin.radd _ _ _ _ q17 _ _ q16 _ _ (Tropic.spot_intro Mist.kit q12 7 q8 23 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log q9))
     have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (Tropic.Lin.rzPlus _ _ _ q15 _ q18)
     have q20 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q12 q3 _ (Tropic.spot_intro Mist.kit q12 2 q3 23 rfl rfl) _ _ (@Tropic.spot_intro _ q12 10 _ 23 rfl rfl) (@Mist.Rule.eq_log q2 q10 (@Mist.Abs.mul _ _ _ _ _)))
     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q12 _ (@Tropic.Lin.radd _ q12 q11 _ (@Tropic.spot_intro _ q12 9 q11 23 rfl rfl) _ _ (@Tropic.spot_intro _ q12 10 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ q12 8 _ 23 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q20
     have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q12 q6 _ (Tropic.spot_intro Mist.kit q12 4 q6 23 rfl rfl) q8 _ (Tropic.spot_intro Mist.kit q12 7 q8 23 rfl rfl) _ _ (@Tropic.spot_intro _ q12 8 _ 23 rfl rfl) rfl) _ q21
     have q23 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q22)
     have q24 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 (ρ i))) (Tropic.Op.leSub Mist.kit q5 (ρ i)) (hy i)
     let q27 := Tropic.Op.sub Mist.kit q2 (ρ i)
     have q32 := fun (q30 : ¬Tropic.Good Mist.kit true false (ρ i)) => Mist.Rule.bridge_np q5 (ρ i) true q24 q30 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     have q33 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (y i) (t i)
     have q38 := Tropic.spot_intro Mist.kit q12 3 (Tropic.Op.sub Mist.kit q6 (Real.log (ρ i))) 23 rfl rfl
     have q41 := Tropic.Step.of_zero Mist.kit (Real.log q9) true Real.log_one
     have q42 := @Iff.mp (q7 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q9)) (Tropic.Op.leSub Mist.kit q7 q9) (ht i)
     have q70 := fun (q1 : ¬q2 ≤ ρ i) => have q29 := (fun (q26 : Tropic.Good Mist.kit true true q27) => have q28 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q27) (Tropic.Op.leSub Mist.kit q2 (ρ i)) q26 :); (q1 q28 :) :); have q37 := (fun
       (q25 : Tropic.Good Mist.kit true true q5) => have q34 := (Tropic.Step.prod_sign _ _ q7 q10 rfl _ false q25 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q35 := (@Iff.mpr (Tropic.Good Mist.kit true true q2)
       (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q33) q34 :); (Mist.Rule.bridge_pn q2 (ρ i) false q29 (Classical.byContradiction q32) q35 :) :); have q39 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q38
       (Mist.Rule.bridge_lr q5 (ρ i) false q24 q37) :); have q40 := (Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q39 :); have q47 := (fun (q43 : Tropic.Good Mist.kit true true q7) =>
       have q44 := (Tropic.Step.prod_sign _ q5 _ q10 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q43 :); have q45 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10)
       (Mist.Rule.eq_sign _ _ true q33) q44 :); (Mist.Rule.bridge_pn q2 (ρ i) false q29 (Classical.byContradiction q32) q45 :) :); have q48 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q17 (Mist.Rule.bridge_lr q7 q9 false q42 q47) :);
       have q53 := (fun (q49 : Tropic.Good Mist.kit false false q5) => have q50 := (Tropic.Step.prod_sign _ _ q7 q10 rfl _ false (Tropic.Step.of_zero Mist.kit q5 true q49) (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q51 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q33) q50 :); (Mist.Rule.bridge_pn q2 (ρ i) false q29 (Classical.byContradiction q32) q51 :) :); have q58 := (fun
       (q54 : Tropic.Good Mist.kit false false q7) => have q55 := (Tropic.Step.prod_sign _ q5 _ q10 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q7 true q54) :); have q56 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q33) q55 :); (Mist.Rule.bridge_pn q2 (ρ i) false q29 (Classical.byContradiction q32) q56 :) :);
       have q59 := (Tropic.Step.prod_nz Mist.kit q5 q7 q10 rfl q53 q58 :); have q60 := (Tropic.Step.of_zero Mist.kit q11 false (Mist.Rule.log_mul _ _ _ rfl q59) :); have q61 := (Tropic.Lin.ofGood Mist.kit q12 true q4 false q11
       (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro Mist.kit q12 9 q11 23 rfl rfl) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q48 (Tropic.Pack.spot (Nat.pow 23 9)) q61 :);
       have q63 := (Tropic.Lin.plus Mist.kit q12 true q4 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q16 q41) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))
       (Tropic.Pack.spot (Nat.pow 23 9))) q62 :); have q68 := (fun (q64 : Tropic.Good Mist.kit true true (ρ i)) => have q65 := (Tropic.Step.prod_sign Mist.kit q5 q7 q10 rfl true false (Mist.Rule.bridge_nn q5 (ρ i) true q24 q64)
       (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q66 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q33) q65 :); (Mist.Rule.bridge_pn q2 (ρ i) false q29
       (Classical.byContradiction q32) q66 :) :); (Tropic.Lin.finish Mist.kit q12 true q4 true (Tropic.Pack.spot (Nat.pow 23 0)) (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))
                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))
                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.spot (Nat.pow 23 9)))))
                                                     (Tropic.Lin.plus _ _ _ _ _ q40 _ q63) 0 (@Tropic.checked _ q12 _ 23 rfl rfl) (Mist.Rule.bridge_s q2 (ρ i) false q29 q68) :)
     exact Classical.byContradiction q70)
  have iff {x} (hx : x ∈ D) : g x = y ↔ x = y * U x := by
    rw [funext_iff, funext_iff]
    exact forall_congr' fun i => div_eq_iff (fun h => by
      have := hU _ hx i
      rw [h, map_zero] at this
      exact zero_ne_one this)
  -- For target `y`, solve `t = U (y * t)` on the closed unit polydisc.
  obtain ⟨t, ⟨ht, he⟩, uniq⟩ := fixed w (fun t => U (y * t))
    (fun _ ht i => (hU _ (inD ht) i).le) hK hK'
    (fun t s ht hs d hd h => hlip _ _ (inD ht) (inD hs) d hd (fun i => by
      rw [Pi.mul_apply, Pi.mul_apply, ← mul_sub]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := DFunLike.coe (World.v w) (y i * (t i - s i))
       let q3 := Tropic.Op.add Mist.kit (Real.log (ρ i)) (Real.log d)
       let q4 := Tropic.Op.mul Mist.kit (ρ i) d
       let q5 := Real.log q4
       let q6 := Tropic.Op.sub Mist.kit q3 q5
       let q7 := Real.log q2
       let q8 := Tropic.Op.sub Mist.kit q7 q5
       let q9 := DFunLike.coe (World.v w) (y i)
       let q10 := Real.log q9
       let q11 := DFunLike.coe (World.v w) (t i - s i)
       let q12 := Real.log q11
       let q13 := Tropic.Op.add Mist.kit q10 q12
       let q14 := Tropic.Op.mul Mist.kit q9 q11
       let q15 := Tropic.Op.sub Mist.kit q13 (Real.log q14)
       let q16 : (Tropic.Basis Mist.kit) := { base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log (ρ i)) (Tropic.fork Mist.kit 1 (fun h => Real.log d) fun h => q3))
                                                (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => q6) fun h => q5) (Tropic.fork Mist.kit 5 (fun h => q8) fun h => q7))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h =>
         Tropic.Op.sub Mist.kit q10 (Real.log (ρ i))) (Tropic.fork Mist.kit 8 (fun h => q10) fun h => Tropic.Op.sub Mist.kit q12 (Real.log d))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q12) fun h => q13)
         (Tropic.fork Mist.kit 12 (fun h => q15) fun h => Real.log q14))) }
       have q17 := Tropic.spot_intro Mist.kit q16 0 (Real.log (ρ i)) 29 rfl rfl
       have q18 := Tropic.spot_intro Mist.kit q16 1 (Real.log d) 29 rfl rfl
       have q19 := Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ (Tropic.spot_intro Mist.kit q16 2 q3 29 rfl rfl) (@Eq.refl ℝ q3)
       have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q16 3 q6 29 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q16 4 q5 29 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q16 2 q3 29 rfl rfl) (Tropic.Op.subRow Mist.kit q3 q5)
       have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q20
       have q22 := Tropic.Lin.radd Mist.kit q16 q8 (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.spot_intro Mist.kit q16 5 q8 29 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.spot_intro Mist.kit q16 4 q5 29 rfl rfl) q7 (Tropic.Pack.spot
         (Nat.pow 29 6)) (Tropic.spot_intro Mist.kit q16 6 q7 29 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q5)
       have q23 := Tropic.Lin.rzNeg Mist.kit q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) q22
       have q24 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q16 7 _ 29 rfl rfl) _ _ q17 _ _ (Tropic.spot_intro Mist.kit q16 8 q10 29 rfl rfl) (Tropic.Op.subRow Mist.kit q10 (Real.log (ρ i)))
       have q25 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q24)
       have q26 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q16 q7 _ (Tropic.spot_intro Mist.kit q16 6 q7 29 rfl rfl) _ _ (@Tropic.spot_intro _ q16 13 _ 29 rfl rfl) (@Mist.Rule.eq_log q2 q14 (@Mist.Abs.mul _ _ _ _ _)))
       have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q16 _ (@Tropic.Lin.radd _ q16 q15 _ (@Tropic.spot_intro _ q16 12 q15 29 rfl rfl) _ _ (@Tropic.spot_intro _ q16 13 _ 29 rfl rfl) q13 _
         (@Tropic.spot_intro _ q16 11 q13 29 rfl rfl) (@Tropic.Op.subRow _ q13 _))) _ q26
       have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q16 8 q10 29 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q16 10 q12 29 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q16 11 q13 29 rfl rfl) (@Eq.refl ℝ q13)
       have q29 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q16 9 _ 29 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro Mist.kit q16 10 q12 29 rfl rfl) (Tropic.Op.subRow Mist.kit q12 (Real.log d))
       have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q29 _ q28) _ q27
       have q31 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q30)
       have q36 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 (ρ i))) (Tropic.Op.leSub Mist.kit q9 (ρ i)) (hy i)
       have q38 := fun (q35 : ¬Tropic.Good Mist.kit true false (ρ i)) => Mist.Rule.bridge_np q9 (ρ i) true q36 q35 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
       have q40 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 d)) (Tropic.Op.leSub Mist.kit q11 d) (h i)
       have q42 := fun (q39 : ¬Tropic.Good Mist.kit true false d) => Mist.Rule.bridge_np q11 d true q40 q39 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
       have q43 := Tropic.Step.prod_sign _ _ _ q4 rfl _ _ (Classical.byContradiction q38) (Classical.byContradiction q42)
       have q44 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (y i) (t i - s i)
       have q62 := Tropic.spot_intro Mist.kit q16 7 (Tropic.Op.sub Mist.kit q10 (Real.log (ρ i))) 29 rfl rfl
       have q68 := Tropic.spot_intro Mist.kit q16 9 (Tropic.Op.sub Mist.kit q12 (Real.log d)) 29 rfl rfl
       have q87 := fun (q1 : ¬q2 ≤ ρ i * d) => have q34 := (fun (q33 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q4)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q2 q4) q33) :); have q48 := (fun
         (q32 : Tropic.Good Mist.kit false false (ρ i)) => have q45 := (Mist.Rule.bridge_nn q9 (ρ i) true q36 (Tropic.Step.of_zero Mist.kit (ρ i) true q32) :); have q46 := (Tropic.Step.prod_sign Mist.kit q9 q11 q14 rfl true false q45
         (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q47 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q14) (Mist.Rule.eq_sign _ _ true q44) q46 :);
         (Mist.Rule.bridge_pn q2 q4 false q34 q43 q47 :) :); have q53 := (fun (q49 : Tropic.Good Mist.kit false false d) => have q50 := (Mist.Rule.bridge_nn q11 d true q40 (Tropic.Step.of_zero Mist.kit d true q49) :);
         have q51 := (Tropic.Step.prod_sign Mist.kit q9 q11 q14 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q50 :); have q52 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q14)
         (Mist.Rule.eq_sign _ _ true q44) q51 :); (Mist.Rule.bridge_pn q2 q4 false q34 q43 q52 :) :); have q54 := (Tropic.Step.prod_nz Mist.kit (ρ i) d q4 rfl q48 q53 :); have q55 := (Tropic.Step.of_zero Mist.kit q6 true
         (Mist.Rule.log_mul _ _ _ rfl q54) :); have q56 := (Tropic.Lin.ofGood Mist.kit q16 true q8 true q6 (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.spot_intro Mist.kit q16 3 q6 29 rfl rfl) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ _ q31
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q56 :); have q61 := (fun (q58 : Tropic.Good Mist.kit true true q9) => have q59 := (Tropic.Step.prod_sign _ _ q11 q14 rfl _ false q58 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :);
         have q60 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q14) (Mist.Rule.eq_sign _ _ true q44) q59 :); (Mist.Rule.bridge_pn q2 q4 false q34 q43 q60 :) :);
         have q63 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q62 (Mist.Rule.bridge_lr q9 (ρ i) false q36 q61) :); have q67 := (fun (q64 : Tropic.Good Mist.kit true true q11) => have q65 := (Tropic.Step.prod_sign _ q9 _ q14 rfl false _
         (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q64 :); have q66 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q14) (Mist.Rule.eq_sign _ _ true q44) q65 :);
         (Mist.Rule.bridge_pn q2 q4 false q34 q43 q66 :) :); have q69 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q68 (Mist.Rule.bridge_lr q11 d false q40 q67) :); have q73 := (fun (q70 : Tropic.Good Mist.kit false false q9) =>
         have q71 := (Tropic.Step.prod_sign _ _ q11 q14 rfl _ false (Tropic.Step.of_zero Mist.kit q9 true q70) (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q72 := (@Iff.mpr (Tropic.Good Mist.kit true true q2)
         (Tropic.Good Mist.kit true true q14) (Mist.Rule.eq_sign _ _ true q44) q71 :); (Mist.Rule.bridge_pn q2 q4 false q34 q43 q72 :) :); have q77 := (fun (q74 : Tropic.Good Mist.kit false false q11) =>
         have q75 := (Tropic.Step.prod_sign _ q9 _ q14 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q11 true q74) :); have q76 := (@Iff.mpr (Tropic.Good Mist.kit true true q2)
         (Tropic.Good Mist.kit true true q14) (Mist.Rule.eq_sign _ _ true q44) q75 :); (Mist.Rule.bridge_pn q2 q4 false q34 q43 q76 :) :); have q78 := (Tropic.Step.prod_nz Mist.kit q9 q11 q14 rfl q73 q77 :);
         have q79 := (Tropic.Step.of_zero Mist.kit q15 false (Mist.Rule.log_mul _ _ _ rfl q78) :); have q80 := (Tropic.Lin.ofGood Mist.kit q16 true q8 false q15 (Tropic.Pack.spot (Nat.pow 29 12))
         (Tropic.spot_intro Mist.kit q16 12 q15 29 rfl rfl) q79 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))) q69 (Tropic.Pack.spot (Nat.pow 29 12)) q80 :);
         have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) q63 _ q81 :); have q85 := (fun (q83 : Tropic.Good Mist.kit true true q4) => Tropic.Step.prod_nz Mist.kit (ρ i) d q4 (@Eq.refl ℝ q4) q48 q53
         (Tropic.Step.sign_zero _ _ q43 q83) :); (Tropic.Lin.finish Mist.kit q16 true q8 true (Tropic.Pack.spot (Nat.pow 29 5)) (@Tropic.spot_intro _ _ 5 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))
                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))))))
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 29 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))))
                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 29 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.spot
                                                    (Nat.pow 29 12))))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q82) 0 (@Tropic.checked _ q16 _ 29 rfl rfl) (Mist.Rule.bridge_s q2 q4 false q34 q85) :)
       exact Classical.byContradiction q87)))
  refine ⟨y * t, ⟨inD ht, (iff (inD ht)).mpr (by rw [he])⟩, ?_⟩
  rintro x ⟨hx, he'⟩
  rw [iff hx] at he'
  rw [← uniq (U x) ⟨fun i => (hU _ hx i).le, congrArg U he'.symm⟩]
  exact he'

open Polynomial in
/-- Hensel: the number of zeros on the closed polydisc is exactly
the product of the exponents. -/
theorem count : {x : ι → ℂ | (∀ i, w.v (x i) ≤ ρ i) ∧ ∀ i, f i x = 0}.ncard = ∏ i, n i := by
  classical
  let D : Set (ι → ℂ) := {x | ∀ i, w.v (x i) ≤ ρ i}
  let U x i := branch w (n i) (1 - error n c f i x / c)
  let g (x : ι → ℂ) i := x i / U x i
  have hc : c ≠ 0 := fun h => H.cpos.ne (w.v.eq_zero.mpr h).symm
  have spec {x} (hx : x ∈ D) (i) :
      U x i ^ n i = 1 - error n c f i x / c ∧ w.v (U x i - 1) < 1 := by
    apply branch_spec (H.positive i)
    rw [sub_sub_cancel_left]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := error n c f i x / c
     let q3 := DFunLike.coe (World.v w) (-q2)
     let q4 := Tropic.Step.one Mist.kit
     let q5 := Real.log q3
     let q6 := DFunLike.coe (World.v w) (error n c f i x)
     let q7 := Real.log q6
     let q8 := DFunLike.coe (World.v w) c
     let q9 := Real.log q8
     let q10 := Tropic.Op.sub Mist.kit q9 (Real.log B)
     let q11 := DFunLike.coe (World.v w) q2
     let q12 := Tropic.Op.inv Mist.kit q8
     let q13 := Tropic.Op.div Mist.kit q6 q8
     let q14 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q12)) (Real.log q13)
     let q15 : (Tropic.Basis Mist.kit) := { base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) q5) (Tropic.fork Mist.kit 1 (fun h => q5) fun h =>
                                              Real.log q4)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit q7 (Real.log B)) fun h => Real.log B) (Tropic.fork Mist.kit 5 (fun h => q7) fun h => q10)))
                                              (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => q9) (Tropic.fork Mist.kit 8 (fun h => Real.log q11) fun h => Real.log q12)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
       Tropic.Step.zero Mist.kit) fun h => Tropic.Op.add Mist.kit q7 (Real.log q12)) (Tropic.fork Mist.kit 12 (fun h => q14) fun h => Real.log q13))) }
     have q16 := Tropic.spot_intro Mist.kit q15 8 (Real.log q11) 29 rfl rfl
     have q17 := Mist.Rule.eq_log _ _ (@Mist.Abs.neg ℂ Complex.instField (World.v w) q2)
     have q18 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q15 1 q5 29 rfl rfl) _ _ q16 q17
     have q19 := Tropic.spot_intro Mist.kit q15 4 (Real.log B) 29 rfl rfl
     have q20 := Tropic.Lin.radd Mist.kit q15 q10 (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.spot_intro Mist.kit q15 6 q10 29 rfl rfl) (Real.log B) (Tropic.Pack.spot (Nat.pow 29 4)) q19 q9 (Tropic.Pack.spot (Nat.pow 29 7))
       (Tropic.spot_intro Mist.kit q15 7 q9 29 rfl rfl) (Tropic.Op.subRow Mist.kit q9 (Real.log B))
     have q21 := Tropic.Lin.rzNeg Mist.kit q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7)))) q20
     have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzNeg _ _ _ q18)
     have q23 := Tropic.spot_intro Mist.kit q15 2 (Real.log q4) 29 rfl rfl
     have q24 := Tropic.spot_intro Mist.kit q15 0 (Tropic.Op.sub Mist.kit (Real.log q4) q5) 29 rfl rfl
     have q25 := Tropic.Lin.radd _ _ _ _ q24 _ _ (Tropic.spot_intro Mist.kit q15 1 q5 29 rfl rfl) _ _ q23 (Tropic.Op.subRow Mist.kit (Real.log q4) q5)
     have q26 := Tropic.spot_intro Mist.kit q15 3 (Tropic.Op.sub Mist.kit q7 (Real.log B)) 29 rfl rfl
     have q27 := Tropic.Lin.radd _ _ _ _ q26 _ _ q19 _ _ (Tropic.spot_intro Mist.kit q15 5 q7 29 rfl rfl) (Tropic.Op.subRow Mist.kit q7 (Real.log B))
     have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q25 _ q27) _ q22
     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q15 _ (@Tropic.Lin.radd _ q15 _ _ (@Tropic.spot_intro _ q15 9 _ 29 rfl rfl) q9 _ (Tropic.spot_intro Mist.kit q15 7 q9 29 rfl rfl) _ _ (@Tropic.spot_intro _ q15 10 _ 29 rfl rfl)
       (@Mist.Rule.log_inv q8))) _ (@Tropic.Lin.radd _ q15 q7 _ (Tropic.spot_intro Mist.kit q15 5 q7 29 rfl rfl) _ _ (@Tropic.spot_intro _ q15 9 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ q15 11 _ 29 rfl rfl) rfl)
     have q30 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q15 _ _ q16 _ _ (@Tropic.spot_intro _ q15 13 _ 29 rfl rfl) (@Mist.Rule.eq_log q11 q13 (@Mist.Abs.div _ _ _ _ c)))
     have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q15 _ (@Tropic.Lin.radd _ q15 q14 _ (@Tropic.spot_intro _ q15 12 q14 29 rfl rfl) _ _ (@Tropic.spot_intro _ q15 13 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ q15 11 _ 29 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q30
     have q32 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q31)
     have q33 := Tropic.spot_intro Mist.kit q15 10 (Tropic.Step.zero Mist.kit) 29 rfl rfl
     have q34 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q35 := Tropic.Lin.ofGood Mist.kit q15 true q10 true (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 29 10)) q33 q34
     have q36 := Tropic.Step.of_zero Mist.kit (Real.log q4) false Real.log_one
     have q37 := Tropic.Lin.plus Mist.kit q15 true q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) q35 (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q23 q36)
     have q38 := Tropic.Lin.plus Mist.kit q15 true q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))))))) (Tropic.Lin.ofZero _ _ true q10 _ q32) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.spot
       (Nat.pow 29 2))) q37
     have q45 := Mist.Rule.eq_sign _ _ true (@Mist.Abs.neg ℂ Complex.instField (World.v w) q2)
     have q46 := @Mist.Abs.div ℂ Complex.instField (World.v w) (error n c f i x) c
     have q47 := Tropic.Step.inv_good Mist.kit q8 q12 rfl true false
     have q48 := Iff.mpr q47 (@And.left _ _ (@Mist.Abs.basic _ _ _ c))
     have q54 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 B)) (Tropic.Op.leSub Mist.kit q6 B) (bound H hx i)
     have q66 := fun (q63 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 B)) => have q64 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 B)) (Tropic.Op.leSub Mist.kit q8 B) q63 :);
       (Iff.mp (Tropic.Op.ltNot Mist.kit B q8) (small H) q64 :)
     have q69 := fun (q67 : ¬Tropic.Good Mist.kit true false B) => Mist.Rule.bridge_np q6 B true q54 q67 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     have q70 := Tropic.Step.inv_good Mist.kit q8 q12 rfl true true
     have q72 := fun (q62 : Tropic.Good Mist.kit false false q12) => Mist.Rule.bridge_pn q8 B false q66 (Classical.byContradiction q69) (Iff.mp q70 (Tropic.Step.of_zero _ _ true q62))
     have q85 := fun (q1 : ¬q3 < 1) => have q41 := (fun (q39 : ¬Tropic.Op.le Mist.kit q4 q3) => have q40 := (@Iff.mpr (q3 < 1) _ (Tropic.Op.ltNot Mist.kit q3 q4) q39 :); (q1 q40 :) :); have q42 := (@Iff.mp _ (Tropic.Good Mist.kit true true
       (Tropic.Op.sub Mist.kit q4 q3)) (Tropic.Op.leSub Mist.kit q4 q3) (Classical.byContradiction q41) :); have q43 := (Mist.Rule.bridge_lr q4 q3 false q42 (Tropic.Step.pos_one Mist.kit) :); have q53 := (fun
       (q44 : Tropic.Good Mist.kit true true q6) => have q49 := (Tropic.Step.prod_sign _ _ _ q13 (Tropic.Op.divRow Mist.kit q6 q8) _ _ q44 q48 :); have q50 := (@Iff.mpr (Tropic.Good Mist.kit true true q11)
       (Tropic.Good Mist.kit true true q13) (Mist.Rule.eq_sign _ _ true q46) q49 :); have q51 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q11) q45 q50 :); (Tropic.Step.pos_one _
       (Mist.Rule.bridge_nn q4 q3 true q42 q51) :) :); have q55 := (Tropic.Lin.ofGood _ _ true q10 true _ _ q26 (Mist.Rule.bridge_lr q6 B false q54 q53) :); have q61 := (fun (q56 : Tropic.Good Mist.kit false false q6) =>
       have q57 := (Tropic.Step.prod_sign _ _ _ q13 (Tropic.Op.divRow Mist.kit q6 q8) _ _ (Tropic.Step.of_zero Mist.kit q6 true q56) q48 :); have q58 := (@Iff.mpr (Tropic.Good Mist.kit true true q11) (Tropic.Good Mist.kit true true q13)
       (Mist.Rule.eq_sign _ _ true q46) q57 :); have q59 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q11) q45 q58 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q4 q3 true q42 q59) :) :);
       have q73 := (Tropic.Step.prod_nz Mist.kit q6 q12 q13 (Tropic.Op.divRow Mist.kit q6 q8) q61 q72 :); have q74 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q6 q8) q73 :);
       have q75 := (Tropic.Lin.ofGood Mist.kit q15 true q10 false q14 (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.spot_intro Mist.kit q15 12 q14 29 rfl rfl) (Tropic.Step.of_zero Mist.kit q14 false q74) :);
       have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q55 (Tropic.Pack.spot (Nat.pow 29 12)) q75 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))
       (Tropic.Lin.ofGood _ _ true q10 true _ _ q24 q43) _ q76 :); have q83 := (fun (q78 : Tropic.Good Mist.kit true true B) => have q79 := (Tropic.Step.prod_sign Mist.kit q6 q12 q13 (Tropic.Op.divRow Mist.kit q6 q8) true false
       (Mist.Rule.bridge_nn q6 B true q54 q78) q48 :); have q80 := (@Iff.mpr (Tropic.Good Mist.kit true true q11) (Tropic.Good Mist.kit true true q13) (Mist.Rule.eq_sign _ _ true q46) q79 :); have q81 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q11) q45 q80 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q4 q3 true q42 q81) :) :);
       (Tropic.Lin.finish Mist.kit q15 true q10 true (Tropic.Pack.spot (Nat.pow 29 6)) (@Tropic.spot_intro _ _ 6 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot
          (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5))
          (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot
          (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))))))) (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 29 3))) (Tropic.Pack.spot (Nat.pow 29 12))))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q77) 0 (@Tropic.checked _ q15 _ 29 rfl rfl) (Mist.Rule.bridge_s q8 B false q66 q83) :)
     exact Classical.byContradiction q85)
  have unit {x} (hx : x ∈ D) (i) : w.v (U x i) = 1 := by (set_option backward.isDefEq.respectTransparency false in
                                                          rename_i qi1
                                                          let q2 := DFunLike.coe (World.v w) (U x i)
                                                          let q3 := Tropic.Step.one Mist.kit
                                                          let q4 := DFunLike.coe (World.v w) (U x i - 1)
                                                          let q5 := Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)
                                                          let q6 := DFunLike.coe (World.v w) 1
                                                          let q7 := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
                                                          let q8 : (Tropic.Basis Mist.kit) := { base := 11, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4)
                                                                                                  (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q4))) (Tropic.fork Mist.kit 5
                                                            (Tropic.fork Mist.kit 4 (fun h => Real.log q6) fun h => q7) (Tropic.fork Mist.kit 6 (fun h => Real.log q2) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6))) }
                                                          have q9 := Tropic.spot_intro Mist.kit q8 3 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q4)) 11 rfl rfl
                                                          have q10 := Tropic.spot_intro Mist.kit q8 1 (Real.log q4) 11 rfl rfl
                                                          have q11 := Tropic.spot_intro Mist.kit q8 4 (Real.log q6) 11 rfl rfl
                                                          have q12 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q4)
                                                          have q13 := Tropic.spot_intro Mist.kit q8 2 (Real.log q3) 11 rfl rfl
                                                          have q14 := Mist.Rule.eq_log _ q3 (@Mist.Abs.one ℂ Complex.instField (World.v w))
                                                          have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 q12) _ (Tropic.Lin.req _ _ _ _ q11 _ _ q13 q14)
                                                          have q16 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q4)
                                                          have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q8 0 q5 11 rfl rfl) _ _ q10 _ _ q13 q16
                                                          have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q15
                                                          have q20 := Tropic.spot_intro Mist.kit q8 6 (Real.log q2) 11 rfl rfl
                                                          have q21 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
                                                          have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q8 5 q7 11 rfl rfl) _ _ q13 _ _ q20 q21
                                                          have q23 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q6)
                                                          have q24 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q8 7 _ 11 rfl rfl) _ _ q11 _ _ q20 q23
                                                          have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q24) _ (Tropic.Lin.req _ _ _ _ q11 _ _ q13 q14)
                                                          have q26 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q25)
                                                          let q33 := Tropic.Op.sub Mist.kit q2 q3
                                                          have q37 := fun (q35 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q4)) => @Iff.mp (q4 < 1) _ (Tropic.Op.ltNot Mist.kit q4 q3) (And.right (spec hx i)) (@Iff.mpr _ _
                                                            (@Tropic.Op.leSub _ q3 q4) q35)
                                                          have q38 := Mist.Rule.bridge_pn q3 q4 false q37 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
                                                          have q40 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus _ q8 _ (@Tropic.Lin.rzNeg _ q8 _ q22) _ (@Tropic.Lin.rzPlus _ q8 _ q24 _ (@Tropic.Lin.rzNeg _ q8 _
                                                            (Tropic.Lin.req _ _ _ _ q11 _ _ q13 q14))))
                                                          have q41 := Tropic.spot_intro Mist.kit q8 7 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)) 11 rfl rfl
                                                          have q53 := fun (q51 : Tropic.Good Mist.kit true true q6) => Mist.Rule.bridge_pn q3 q4 false q37 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (@Iff.mp _ _ (@Mist.Rule.eq_sign q6 q3 _
                                                            (@Mist.Abs.one ℂ Complex.instField (World.v w))) q51)
                                                          have q64 := fun (q1 : ¬q2 = 1) => have q56 := (fun (q19 : ¬q6 ≤ DFunLike.coe (World.v w) (U x i - 1)) => have q27 := (Tropic.Op.orElim _ _ (@And.left _ _ (@And.right _ _
                                                            (@Mist.Ultra.sub _ _ _ _ _ qi1))) q19 :); have q28 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q2 q6)) (Tropic.Op.eqSub Mist.kit q2 q6) q27 :);
                                                            have q29 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)) false (Mist.Rule.bridge_eq _ _ q28) :); have q30 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _
                                                            (@Tropic.spot_intro _ q8 7 _ 11 rfl rfl) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ _ q26 (Tropic.Pack.spot (Nat.pow 11 7)) q30 :); have q42 := (Tropic.Step.of_zero Mist.kit
                                                            (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)) true (Mist.Rule.bridge_eq _ _ q28) :); have q43 := (Tropic.Lin.plus _ _ _ _ _ q40 (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q41 q42) :); have q45 := (fun (q39 : ¬Tropic.Good Mist.kit true true q7) => Tropic.Lin.finish Mist.kit q8 true q7 true
                                                            (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro Mist.kit q8 5 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) q43 0 (@Tropic.checked _ q8 _ 11 rfl rfl) q39 :);
                                                            have q47 := (fun (q34 : ¬Tropic.Good Mist.kit true true q33) => Mist.Rule.bridge_s q2 q3 false q34 q38 (Classical.byContradiction q45) :); have q50 := (fun
                                                            (q32 : Tropic.Good Mist.kit true false q33) => have q48 := (Tropic.Step.sign_zero _ _ q32 (Classical.byContradiction q47) :); have q49 := (@Iff.mpr (q2 = 1)
                                                            (Tropic.Good Mist.kit false false q33) (Tropic.Op.eqSub Mist.kit q2 q3) q48 :); (q1 q49 :) :); have q54 := (Mist.Rule.bridge_np q2 q6 false
                                                            (Tropic.Step.of_zero _ _ false q28) q53 :); (Tropic.Lin.finish Mist.kit q8 true q7 false (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro Mist.kit q8 5 q7 11 rfl rfl)
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 11 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot
                                                            (Nat.pow 11 7))) q31 0 (@Tropic.checked _ q8 _ 11 rfl rfl) (Mist.Rule.bridge_sr q2 q3 false q50 q54) :) :); have q57 := (@Iff.mp _ (Tropic.Good Mist.kit true true
                                                            (Tropic.Op.sub Mist.kit q6 q4)) (Tropic.Op.leSub Mist.kit q6 q4) (Classical.byContradiction q56) :); have q58 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q9
                                                            (Mist.Rule.bridge_lr q6 q4 false q57 q53) :); have q59 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q18) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 11 3))) q58 :); have q62 := (fun (q60 : Tropic.Good Mist.kit true true q4) => Mist.Rule.bridge_pn q3 q4 false q37 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (@Iff.mp _ _
                                                            (@Mist.Rule.eq_sign q6 q3 _ (@Mist.Abs.one ℂ Complex.instField (World.v w))) (@Mist.Rule.bridge_nn q6 q4 _ q57 q60)) :);
                                                            (Tropic.Lin.finish Mist.kit q8 true q5 true (Tropic.Pack.spot (Nat.pow 11 0)) (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) q59 0
                                                               (@Tropic.checked _ q8 _ 11 rfl rfl) (Mist.Rule.bridge_s q3 q4 false q37 q62) :)
                                                          exact Classical.byContradiction q64)
  -- Divide each variable by the corresponding branch value.
  have bij : Set.BijOn g D D := by
    apply change_variables U (fun _ => unit) (div_nonneg H.nonneg H.cpos.le)
      ((div_lt_one H.cpos).mpr H.small)
    intro x y hx hy d hd h i
    rw [← pow_distance (H.positive i) (H.unit i) (spec hx i).2 (spec hy i).2,
      (spec hx i).1, (spec hy i).1, sub_sub_sub_cancel_left, ← sub_div, map_div₀, w.v.map_sub]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := DFunLike.coe (World.v w) (error n c f i x - error n c f i y)
     let q3 := DFunLike.coe (World.v w) c
     let q6 := Tropic.Op.div Mist.kit q2 q3
     let q7 := Tropic.Op.div Mist.kit B q3
     let q8 := Tropic.Op.mul Mist.kit q7 d
     let q10 := Tropic.Op.inv Mist.kit q3
     let q17 := Tropic.Op.mul Mist.kit B d
     have q19 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q17)) (Tropic.Op.leSub Mist.kit q2 q17) (lip H hx hy hd h i)
     have q22 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q3
     have q23 := Tropic.Step.inv_good Mist.kit q3 q10 rfl true true
     have q25 := fun (q21 : Tropic.Good Mist.kit false false q10) => @Iff.mp (0 < q3) (¬Tropic.Good Mist.kit true true q3) q22 (cpos H) (Iff.mp q23 (Tropic.Step.of_zero _ _ true q21))
     have q30 := Tropic.Step.inv_good Mist.kit q3 q10 rfl true false
     have q31 := Iff.mpr q30 (@And.left _ _ (@Mist.Abs.basic _ _ _ c))
     let q36 := Real.log q6
     let q37 := Real.log q8
     let q38 := Tropic.Op.sub Mist.kit q36 q37
     let q39 := Real.log q2
     let q40 := Real.log q10
     let q41 := Tropic.Op.add Mist.kit q39 q40
     let q42 := Tropic.Op.sub Mist.kit q41 q36
     let q43 := Tropic.Op.add Mist.kit (Real.log B) q40
     let q44 := Real.log q7
     let q45 := Tropic.Op.sub Mist.kit q43 q44
     let q46 := Tropic.Op.add Mist.kit q44 (Real.log d)
     let q47 := Tropic.Op.sub Mist.kit q46 q37
     let q48 := Tropic.Op.add Mist.kit (Real.log B) (Real.log d)
     let q49 := Real.log q17
     let q50 := Tropic.Op.sub Mist.kit q48 q49
     let q51 : (Tropic.Basis Mist.kit) := { base := 37, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q39) fun h => q40) (Tropic.fork Mist.kit 2 (fun h => q41) fun h => q42))
                                              (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q36) fun h => Real.log B) (Tropic.fork Mist.kit 6 (fun h => q43) (Tropic.fork Mist.kit 7 (fun h => q45) fun h => q44))))
                                              (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Real.log d) fun h => q46) (Tropic.fork Mist.kit 11 (fun h => q47) fun h => q37)) (Tropic.fork Mist.kit 14
       (Tropic.fork Mist.kit 13 (fun h => q38) fun h => q48) (Tropic.fork Mist.kit 15 (fun h => q50) (Tropic.fork Mist.kit 16 (fun h => q49) fun h => Tropic.Op.sub Mist.kit q39 q49)))) }
     have q52 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q51 0 q39 37 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q51 1 q40 37 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q51 2 q41 37 rfl rfl) (@Eq.refl ℝ q41)
     have q53 := Tropic.Lin.radd Mist.kit q51 q42 (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.spot_intro Mist.kit q51 3 q42 37 rfl rfl) q36 (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.spot_intro Mist.kit q51 4 q36 37 rfl rfl) q41
       (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.spot_intro Mist.kit q51 2 q41 37 rfl rfl) (Tropic.Op.subRow Mist.kit q41 q36)
     have q54 := Tropic.Lin.rzNeg Mist.kit q51 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) q53
     have q55 := Tropic.Lin.radd Mist.kit q51 q45 (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.spot_intro Mist.kit q51 7 q45 37 rfl rfl) q44 (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.spot_intro Mist.kit q51 8 q44 37 rfl rfl) q43
       (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.spot_intro Mist.kit q51 6 q43 37 rfl rfl) (Tropic.Op.subRow Mist.kit q43 q44)
     have q56 := Tropic.spot_intro Mist.kit q51 9 (Real.log d) 37 rfl rfl
     have q57 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q51 8 q44 37 rfl rfl) _ _ q56 _ _ (Tropic.spot_intro Mist.kit q51 10 q46 37 rfl rfl) rfl
     have q58 := Tropic.Lin.rzPlus _ _ _ q55 _ (Tropic.Lin.rzNeg _ _ _ q57)
     have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q51 _ (@Tropic.Lin.radd _ q51 _ _ (@Tropic.spot_intro _ q51 5 _ 37 rfl rfl) q40 _ (Tropic.spot_intro Mist.kit q51 1 q40 37 rfl rfl) q43 _
       (@Tropic.spot_intro _ q51 6 q43 37 rfl rfl) rfl)) _ q58
     have q60 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q52 _ q54) _ q59
     have q61 := Tropic.Lin.radd Mist.kit q51 q47 (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.spot_intro Mist.kit q51 11 q47 37 rfl rfl) q37 (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.spot_intro Mist.kit q51 12 q37 37 rfl rfl) q46
       (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.spot_intro Mist.kit q51 10 q46 37 rfl rfl) (Tropic.Op.subRow Mist.kit q46 q37)
     have q62 := Tropic.Lin.radd Mist.kit q51 q38 (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.spot_intro Mist.kit q51 13 q38 37 rfl rfl) q37 (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.spot_intro Mist.kit q51 12 q37 37 rfl rfl) q36
       (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.spot_intro Mist.kit q51 4 q36 37 rfl rfl) (Tropic.Op.subRow Mist.kit q36 q37)
     have q63 := Tropic.Lin.rzNeg Mist.kit q51 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))) q62
     have q64 := Tropic.spot_intro Mist.kit q51 5 (Real.log B) 37 rfl rfl
     have q65 := Tropic.Lin.radd _ _ _ _ q64 _ _ q56 _ _ (Tropic.spot_intro Mist.kit q51 14 q48 37 rfl rfl) rfl
     have q66 := Tropic.Lin.radd Mist.kit q51 q50 (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.spot_intro Mist.kit q51 15 q50 37 rfl rfl) q49 (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.spot_intro Mist.kit q51 16 q49 37 rfl rfl) q48
       (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.spot_intro Mist.kit q51 14 q48 37 rfl rfl) (Tropic.Op.subRow Mist.kit q48 q49)
     have q67 := Tropic.Lin.rzNeg Mist.kit q51 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14)))) q66
     have q68 := Tropic.spot_intro Mist.kit q51 17 (Tropic.Op.sub Mist.kit q39 q49) 37 rfl rfl
     have q69 := Tropic.Lin.radd _ _ _ _ q68 _ _ (Tropic.spot_intro Mist.kit q51 16 q49 37 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q51 0 q39 37 rfl rfl) (Tropic.Op.subRow Mist.kit q39 q49)
     have q70 := Tropic.Lin.rzPlus _ _ _ q65 _ (Tropic.Lin.rzPlus _ _ _ q67 _ q69)
     have q71 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q61 _ q63) _ q70
     have q72 := Tropic.Lin.ofZero _ _ true q38 _ (Tropic.Lin.rzPlus _ _ _ q60 _ q71)
     have q116 := fun (q114 : ¬Tropic.Good Mist.kit true false q17) => Mist.Rule.bridge_np q2 q17 true q19 q114 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     have q133 := fun (q1 : ¬q2 / q3 ≤ B / q3 * d) => have q9 := (fun (q5 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q8)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q6 q8) q5) :); have q106 := (fun
       (q13 : ¬Tropic.Good Mist.kit true true q2) => have q20 := (fun (q16 : Tropic.Good Mist.kit false false B) => have q18 := (Tropic.Step.of_zero _ _ true (Tropic.Step.prod_left Mist.kit B d q17 rfl q16) :); (q13
       (Mist.Rule.bridge_nn q2 q17 true q19 q18) :) :); have q26 := (Tropic.Step.prod_nz Mist.kit B q10 q7 (Tropic.Op.divRow Mist.kit B q3) q20 q25 :); have q29 := (fun (q27 : Tropic.Good Mist.kit false false d) =>
       have q28 := (Tropic.Step.of_zero _ _ true (Tropic.Step.prod_right Mist.kit B d q17 rfl q27) :); (q13 (Mist.Rule.bridge_nn q2 q17 true q19 q28) :) :); have q74 := (fun (q73 : Tropic.Good Mist.kit false false q2) => q13
       (Tropic.Step.of_zero Mist.kit q2 true q73) :); have q75 := (Tropic.Step.prod_nz Mist.kit q2 q10 q6 (Tropic.Op.divRow Mist.kit q2 q3) q74 q25 :); have q76 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q2 q3) q75 :);
       have q77 := (Tropic.Lin.ofGood _ _ _ q38 _ _ _ (Tropic.spot_intro Mist.kit q51 3 q42 37 rfl rfl) (Tropic.Step.of_zero Mist.kit q42 false q76) :); have q78 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit B q3) q26 :);
       have q79 := (Tropic.Lin.ofGood Mist.kit q51 true q38 true q45 (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.spot_intro Mist.kit q51 7 q45 37 rfl rfl) (Tropic.Step.of_zero Mist.kit q45 true q78) :);
       have q80 := (Tropic.Lin.plus Mist.kit q51 true q38 (Tropic.Pack.spot (Nat.pow 37 3)) q77 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7))) q79 :); have q81 := (Mist.Rule.log_mul _ _ _ rfl
       (Tropic.Step.prod_nz _ _ _ _ rfl q26 q29) :); have q82 := (Tropic.Lin.ofGood Mist.kit q51 true q38 true q47 (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.spot_intro Mist.kit q51 11 q47 37 rfl rfl)
       (Tropic.Step.of_zero Mist.kit q47 true q81) :); have q85 := (fun (q83 : Tropic.Good Mist.kit false false q17) => have q84 := (Mist.Rule.bridge_nn q2 q17 true q19 (Tropic.Step.of_zero _ _ true q83) :); (q13 q84 :) :);
       have q86 := (Tropic.Step.of_zero Mist.kit q50 false (Mist.Rule.log_mul _ _ _ rfl q85) :); have q87 := (Tropic.Lin.ofGood _ _ _ q38 _ _ _ (Tropic.spot_intro Mist.kit q51 15 q50 37 rfl rfl) q86 :);
       have q88 := (Tropic.Lin.ofGood _ _ true q38 true _ _ q68 (Mist.Rule.bridge_lr q2 q17 false q19 q13) :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 15)) q87 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 17))) q88 :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11))) q82 _ q89 :); have q91 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q72 _ q80) _ q90 :);
       have q93 := (fun (q35 : ¬Tropic.Good Mist.kit true true q38) => Tropic.Lin.finish Mist.kit q51 true q38 true (Tropic.Pack.spot (Nat.pow 37 13)) (@Tropic.spot_intro _ _ 13 q38 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot
       (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 37 10)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 37 15)) (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 37 0)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11)))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17)))))) q91 0 (@Tropic.checked _ q51 _ 37 rfl rfl) q35 :); have q95 := (fun (q34 : ¬Tropic.Good Mist.kit true true q8) =>
       Mist.Rule.bridge_s _ _ false q9 q34 (Classical.byContradiction q93) :); have q99 := (fun (q14 : Tropic.Good Mist.kit true false B) => have q32 := (Tropic.Step.prod_sign _ _ _ q7 (Tropic.Op.divRow Mist.kit B q3) _ _ q14 q31 :);
       have q97 := (fun (q15 : Tropic.Good Mist.kit true false d) => have q33 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q32 q15 :); have q96 := (Tropic.Step.sign_zero _ _ q33 (Classical.byContradiction q95) :);
       (Tropic.Step.prod_nz _ _ _ _ rfl q26 q29 q96 :) :); have q98 := (Tropic.Step.prod_sign _ _ d q17 rfl _ true q14 (Tropic.Step.sign_cover _ _ q97) :); (q13 (Mist.Rule.bridge_nn q2 q17 true q19 q98) :) :);
       have q101 := (Tropic.Step.prod_sign _ B _ q7 (Tropic.Op.divRow Mist.kit B q3) true _ (Tropic.Step.sign_cover _ _ q99) q31 :); have q104 := (fun (q100 : ¬Tropic.Good Mist.kit true false d) =>
       have q102 := (Tropic.Step.prod_sign _ _ _ _ rfl true true q101 (Tropic.Step.sign_cover _ _ q100) :); have q103 := (Tropic.Step.sign_zero _ _ q102 (Classical.byContradiction q95) :);
       (Tropic.Step.prod_nz _ _ _ _ rfl q26 q29 q103 :) :); have q105 := (Tropic.Step.prod_sign _ B _ q17 rfl true _ (Tropic.Step.sign_cover _ _ q99) (Classical.byContradiction q104) :); (q13
       (Mist.Rule.bridge_nn q2 q17 true q19 q105) :) :); have q107 := (Tropic.Step.prod_sign _ _ _ q6 (Tropic.Op.divRow Mist.kit q2 q3) _ _ (Classical.byContradiction q106) q31 :); have q109 := (fun
       (q4 : Tropic.Good Mist.kit false false B) => have q11 := (Tropic.Step.prod_left Mist.kit B q10 q7 (Tropic.Op.divRow Mist.kit B q3) q4 :); have q12 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl ℝ q8) q11 :);
       (Mist.Rule.bridge_pn q6 q8 false q9 (Tropic.Step.of_zero _ _ false q12) q107 :) :); have q113 := (fun (q110 : Tropic.Good Mist.kit false false d) => have q111 := (Tropic.Step.prod_right _ _ _ _ (@Eq.refl ℝ q8) q110 :);
       (Mist.Rule.bridge_pn q6 q8 false q9 (Tropic.Step.of_zero _ _ false q111) q107 :) :); have q125 := (fun (q117 : Tropic.Good Mist.kit true false B) => have q119 := (Tropic.Step.prod_sign _ _ _ q7
       (Tropic.Op.divRow Mist.kit B q3) _ _ q117 q31 :); have q121 := (fun (q118 : Tropic.Good Mist.kit true false d) => have q120 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q119 q118 :);
       (Mist.Rule.bridge_pn q6 q8 false q9 q120 q107 :) :); have q122 := (Tropic.Step.prod_sign _ _ d q17 rfl _ true q117 (Tropic.Step.sign_cover _ _ q121) :); have q123 := (Tropic.Step.sign_zero _ _
       (Classical.byContradiction q116) q122 :); (Tropic.Step.prod_nz Mist.kit B d q17 (@Eq.refl ℝ q17) q109 q113 q123 :) :); have q127 := (Tropic.Step.prod_sign _ B _ q7 (Tropic.Op.divRow Mist.kit B q3) true _
       (Tropic.Step.sign_cover _ _ q125) q31 :); have q129 := (fun (q126 : ¬Tropic.Good Mist.kit true false d) => have q128 := (Tropic.Step.prod_sign _ _ _ _ rfl true true q127 (Tropic.Step.sign_cover _ _ q126) :);
       (Mist.Rule.bridge_pn q6 q8 false q9 q128 q107 :) :); have q130 := (Tropic.Step.prod_sign _ B _ q17 rfl true _ (Tropic.Step.sign_cover _ _ q125) (Classical.byContradiction q129) :); have q131 := (Tropic.Step.sign_zero _ _
       (Classical.byContradiction q116) q130 :); (Tropic.Step.prod_nz Mist.kit B d q17 (@Eq.refl ℝ q17) q109 q113 q131 :)
     exact Classical.byContradiction q133)
  -- The system becomes the exact diagonal one.
  let S := Fintype.piFinset (fun i => nthRootsFinset (n i) c)
  have mem y : y ∈ S ↔ ∀ i, y i ^ n i = c :=
    Fintype.mem_piFinset.trans (forall_congr' fun i => mem_nthRootsFinset (H.positive i) c)
  have equiv {x} (hx : x ∈ D) : g x ∈ S ↔ ∀ i, f i x = 0 := by
    rw [mem]
    apply forall_congr'
    intro i
    have hU : U x i ≠ 0 := fun h => zero_ne_one
      ((w.v.eq_zero.mpr h).symm.trans (unit hx i))
    unfold g
    rw [div_pow, div_eq_iff (pow_ne_zero _ hU), (spec hx i).1, mul_sub, mul_one,
      mul_div_cancel₀ _ hc, error]
    constructor <;> intro h <;> linear_combination h
  have restricted : Set.BijOn g {x | x ∈ D ∧ ∀ i, f i x = 0} S := by
    refine ⟨fun x hx => (equiv hx.1).mpr hx.2, bij.injOn.mono (fun x hx => hx.1), ?_⟩
    intro y hy
    have hy' : y ∈ D := by
      intro i
      refine le_of_eq ((pow_left_inj₀ (w.v.nonneg _) (H.pos i).le (H.positive i).ne').mp ?_)
      rw [H.scale, ← map_pow, (mem y).mp hy i]
    obtain ⟨x, hx, rfl⟩ := bij.surjOn hy'
    exact ⟨x, ⟨hx, (equiv hx).mp hy⟩, rfl⟩
  refine restricted.ncard_eq.trans ((Set.ncard_coe_finset S).trans ?_)
  exact (Fintype.card_piFinset _).trans
    (Finset.prod_congr rfl fun i _ => grid_card (H.positive i) hc)

end NearDiagonal
end SAV.Inner
