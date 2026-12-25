-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import Mathlib.Algebra.Order.Field.Subfield
public import OAI.NumberTheory.RankCircuits.NSA.Coefficient

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

open Growth

/-!
# Residue at a scale

Realized as a subfield of hyperreals (the inclusion
does not preserve legality!). For any moderate hyperreal, its
`res` is the unique element of this subfield near that input.

-/

namespace Scale

def R (G : Scale) := ↥G.coefficient

variable {G : Scale}

instance : Field G.R := inferInstanceAs (Field ↥G.coefficient)
instance : LinearOrder G.R := inferInstanceAs (LinearOrder ↥G.coefficient)
instance : IsStrictOrderedRing G.R := inferInstanceAs (IsStrictOrderedRing ↥G.coefficient)
instance : Inhabited G.R := ⟨0⟩

/-- A value of the residue field, considered as a hyperreal.
Not legal in families. -/
@[coe] def R.val (x : G.R) : ℝˢ := Subtype.val x
instance : CoeHTCT G.R ℝˢ := ⟨R.val⟩

theorem R.val_injective : Function.Injective (val : G.R → _) :=
  fun _ _ => Subtype.ext

theorem R.mod (x : G.R) : G.Mod x := mod_mem x.property

variable {x y : ℝˢ}

open Classical in
/-- Residue of a moderate element, junk (0) for nonmoderate. -/
def res (G : Scale) (x : ℝˢ) : G.R :=
  if h : G.Mod x then ⟨_,(coefficient_surj h).choose_spec.1⟩ else 0

namespace R

@[simp, norm_cast] theorem val_zero :
    (0 : G.R).val = 0 := rfl
@[simp, norm_cast] theorem val_one :
    (1 : G.R).val = 1 := rfl
@[simp, norm_cast] theorem val_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : G.R).val = ofNat(n) := rfl
@[simp, norm_cast] theorem val_natCast (n : ℕ) :
    (↑n : G.R).val = ↑n := rfl
@[simp, norm_cast] theorem val_intCast (n : ℤ) :
    (↑n : G.R).val = ↑n := rfl
@[simp, norm_cast] theorem val_ratCast (n : ℚ) :
    (↑n : G.R).val = ↑n := rfl
@[simp, norm_cast] theorem val_add (x y : G.R) :
    (x+y : G.R).val = x.val+y.val := rfl
@[simp, norm_cast] theorem val_mul (x y : G.R) :
    (x*y : G.R).val = x.val*y.val := rfl
@[simp, norm_cast] theorem val_sub (x y : G.R) :
    (x-y : G.R).val = x.val-y.val := rfl
@[simp, norm_cast] theorem val_div (x y : G.R) :
    (x/y : G.R).val = x.val/y.val := rfl
@[simp, norm_cast] theorem val_neg (x : G.R) :
    (-x : G.R).val = -x.val := rfl
@[simp, norm_cast] theorem val_inv (x : G.R) :
    (x⁻¹ : G.R).val = x.val⁻¹ := rfl
@[simp, norm_cast] theorem val_pow (x : G.R) (n : ℕ) :
    (x^n : G.R).val = x.val^n := rfl
@[simp, norm_cast] theorem val_zpow (x : G.R) (n : ℤ) :
    (x^n : G.R).val = x.val^n := rfl
@[simp, norm_cast] theorem val_max (x y : G.R) :
    (max x y : G.R).val = max x.val y.val := rfl
@[simp, norm_cast] theorem val_min (x y : G.R) :
    (min x y : G.R).val = min x.val y.val := rfl
@[simp, norm_cast] theorem val_abs (x : G.R) :
    (|x| : G.R).val = |x.val| := rfl

@[simp, norm_cast] theorem val_eq {x y : G.R} : x.val = y.val ↔ x = y :=
  val_injective.eq_iff
@[simp, norm_cast] theorem val_le {x y : G.R} : x.val ≤ y.val ↔ x ≤ y := .rfl
@[simp, norm_cast] theorem val_lt {x y : G.R} : x.val < y.val ↔ x < y := .rfl

theorem gap (x y : G.R) :
    x.val ≠ y.val → ¬ G.Tiny (x.val-y.val) :=
  fun h => nontiny_mem (x-y).property (sub_ne_zero.mpr h)

theorem eq_iff {x y : G.R} : x = y ↔ x.val =ₐ[G.v] y.val := by
  rw [← val_eq]
  (set_option backward.isDefEq.respectTransparency false in
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   let q7 := Tropic.Op.sub q5 (val x) (val y)
   have q10 := fun (q8 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
   have q23 := fun (q1 : ¬(val x = val y ↔ AlmostEq (v G) (val x) (val y))) => have q15 := (fun (q2 : val x = val y) => have q12 := (fun (q3 : Tropic.Cmp q5 (v G) q6 q7) => Tropic.Step.cmp_link _ _ _ _ q3 q10 (@Iff.mp _ _
     (@Tropic.Op.eqSub q5 _ _) q2) :); have q13 := (@Iff.mpr _ (¬Tropic.Cmp q5 (v G) q6 q7) (Iff.refl (¬Grow (v G) 1 (val x - val y))) q12 :); have q14 := (Tropic.Op.iffPos _ (AlmostEq (v G) (val x) (val y)) q2 q13 :); (q1 q14 :) :);
     have q16 := (Tropic.Op.impApp _ _ (@gap G x y) (Iff.mpr (Iff.refl (¬val x = val y)) q15) :); have q19 := (fun (q17 : ¬¬Grow (v G) 1 (val x - val y)) => have q18 := (Tropic.Op.iffNeg _ (AlmostEq (v G) (val x) (val y)) q15 q17 :);
     (q1 q18 :) :); have q20 := (@Iff.mp _ (¬Tropic.Cmp q5 (v G) q6 q7) (Iff.refl (¬Grow (v G) 1 (val x - val y))) (Classical.byContradiction q19) :); have q21 := (@Iff.mpr _ (¬Tropic.Cmp q5 (v G) q6 q7) (Iff.refl (¬Grow (v G) 1
     (val x - val y))) q20 :); (@Iff.mp _ (¬¬Grow (v G) 1 (val x - val y)) (Iff.refl (¬Tiny G (val x - val y))) q16 q21 :)
   exact Classical.byContradiction q23)
theorem le_iff {x y : G.R} : x ≤ y ↔ x.val ≤ₐ[G.v] y.val := by
  rw [← val_le]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q4 := Tropic.Op.sub q3 (val x) (val y)
   let q5 := max (val x - val y) 0
   let q6 := Tropic.Op.sub q3 q5 q4
   let q7 := Tropic.Step.zero q3
   let q8 := Tropic.Op.sub q3 q5 q7
   let q9 := Tropic.Step.one q3
   let q10 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q6) (Tropic.fork q3 1 (fun h => q4) fun h => q5)) (Tropic.fork q3 3 (fun h => q8) (Tropic.fork q3 4 (fun h => q7) fun h => q9)) }
   have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q10 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q3 q10 1 q4 11 rfl rfl) _ _ (Tropic.spot_intro q3 q10 2 q5 11 rfl rfl) (Tropic.Op.subRow q3 q5 q4)
   have q12 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzNeg _ _ _ q11)
   have q16 := Tropic.Lin.rzPlus _ _ _ q11 _ (@Tropic.Lin.rzNeg q3 q10 _ (@Tropic.Lin.radd q3 q10 q8 _ (Tropic.spot_intro q3 q10 3 q8 11 rfl rfl) q7 _ (@Tropic.spot_intro q3 q10 4 q7 11 rfl rfl) q5 _
     (Tropic.spot_intro q3 q10 2 q5 11 rfl rfl) (@Tropic.Op.subRow q3 q5 q7)))
   have q17 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q7)
   have q18 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q3 q10 4 q7 11 rfl rfl) q17
   have q19 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q16) (Tropic.Pack.spot (Nat.pow 11 4)) q18
   let q24 := Tropic.Step.two q3
   have q25 := Tropic.Lin.ofZero _ _ false q5 _ (@Tropic.Lin.rzNeg q3 q10 _ (@Tropic.Lin.radd q3 q10 q8 _ (Tropic.spot_intro q3 q10 3 q8 11 rfl rfl) q7 _ (Tropic.spot_intro q3 q10 4 q7 11 rfl rfl) q5 _
     (Tropic.spot_intro q3 q10 2 q5 11 rfl rfl) (@Tropic.Op.subRow q3 q5 q7)))
   have q26 := Tropic.Lin.ofGood _ _ false q5 false _ _ (Tropic.spot_intro q3 q10 4 q7 11 rfl rfl) rfl
   have q34 := fun (q32 : Tropic.Good q3 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q32)
   have q64 := Tropic.checked q3 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1))) 11 rfl rfl
   have q114 := Tropic.Lin.ofGood _ _ true q4 false _ _ (Tropic.spot_intro q3 q10 0 q6 11 rfl rfl) (Tropic.Op.maxX q3 q4 q7)
   have q141 := fun (q1 : ¬(val x ≤ val y ↔ AlmostLE (v G) (val x) (val y))) => have q48 := (fun (q15 : val x ≤ val y) => have q20 := (@Iff.mp _ (Tropic.Good q3 true true q4) (Tropic.Op.leSub q3 (val x) (val y)) q15 :);
     have q21 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q3 q10 1 q4 11 rfl rfl) q20 :); have q31 := (fun (q29 : ¬Tropic.Cmp q3 (v G) q9 q5) => have q30 := (Tropic.Op.iffPos _ (AlmostLE (v G) (val x) (val y)) q15 (@Iff.mpr _ _
     (@Iff.refl _) q29) :); (q1 q30 :) :); have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q34 :); have q37 := (fun (q23 : ¬Tropic.Cmp q3 q24 q5 q8) => have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q3 q10 3 q8 11 rfl rfl) q23 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q26 (Tropic.Pack.spot (Nat.pow 11 3)) q27 :); (Tropic.Lin.finish q3 q10 false q5 false (Tropic.Pack.spot
     (Nat.pow 11 2)) (Tropic.spot_intro q3 q10 2 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q28) 0 (@Tropic.checked q3 q10 _ 11 rfl rfl) q35 :) :); have q39 := (fun
     (q22 : ¬Tropic.Good q3 false false q6) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q35 (Tropic.Op.maxComp q3 q4 q7 q22) :); have q40 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q39) :);
     have q41 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q3 q10 0 q6 11 rfl rfl) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q21 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 0))) q41 :); have q46 := (fun (q43 : Tropic.Good q3 true true q8) => have q44 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q3 q4 q7) q43 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q35 q44 :) :);
     (Tropic.Lin.finish q3 q10 true q8 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q3 q10 3 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))
     (Tropic.Lin.plus _ _ _ _ _ q19 _ q42) 0 (@Tropic.checked q3 q10 _ 11 rfl rfl) q46 :) :); have q50 := (fun (q14 : ¬¬Grow (v G) 1 q5) => have q49 := (Tropic.Op.iffNeg _ (AlmostLE (v G) (val x) (val y)) q48 q14 :); (q1 q49 :) :);
     have q51 := (@Iff.mp _ (¬Tropic.Cmp q3 (v G) q9 q5) (@Iff.refl _) (Classical.byContradiction q50) :); have q77 := (fun (q52 : Tropic.Good q3 false false q4) => have q53 := (@Iff.mpr _ (Tropic.Good q3 true true q4) (Tropic.Op.leSub q3
     (val x) (val y)) (Tropic.Step.of_zero _ _ true q52) :); have q54 := (@Iff.mp _ (Tropic.Good q3 true true q4) (Tropic.Op.leSub q3 (val x) (val y)) q53 :); have q55 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _
     (Tropic.spot_intro q3 q10 1 q4 11 rfl rfl) q54 :); have q60 := (fun (q58 : ¬Tropic.Cmp q3 (v G) q9 q5) => have q59 := (Tropic.Op.iffPos _ (AlmostLE (v G) (val x) (val y)) q53 (@Iff.mpr _ _ (@Iff.refl _) q58) :); (q1 q59 :) :);
     have q61 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q60) q34 :); have q66 := (fun (q57 : ¬Tropic.Cmp q3 q24 q5 q8) => have q62 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q3 q10 3 q8 11 rfl rfl) q57 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q26 (Tropic.Pack.spot (Nat.pow 11 3)) q62 :); (Tropic.Lin.finish q3 q10 false q5 false (Tropic.Pack.spot
     (Nat.pow 11 2)) (Tropic.spot_intro q3 q10 2 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q63) 0 q64 q61 :) :); have q68 := (fun (q56 : ¬Tropic.Good q3 false false q6) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q66) q61 (Tropic.Op.maxComp q3 q4 q7 q56) :); have q69 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q68) :); have q70 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _
     (Tropic.spot_intro q3 q10 0 q6 11 rfl rfl) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q55 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q70 :); have q75 := (fun
     (q72 : Tropic.Good q3 true true q8) => have q73 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q3 q4 q7) q72 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q66) q61 q73 :) :); (Tropic.Lin.finish q3 q10 true q8 true
     (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q3 q10 3 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))
     (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q71) 0
     (@Tropic.checked q3 q10 _ 11 rfl rfl) q75 :) :); have q105 := (fun (q80 : val x = val y) => have q81 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ _) q80) :); have q82 := (@Iff.mpr _ (Tropic.Good q3 true true q4)
     (Tropic.Op.leSub q3 (val x) (val y)) q81 :); have q83 := (@Iff.mp _ (Tropic.Good q3 true true q4) (Tropic.Op.leSub q3 (val x) (val y)) q82 :); have q84 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _
     (Tropic.spot_intro q3 q10 1 q4 11 rfl rfl) q83 :); have q89 := (fun (q87 : ¬Tropic.Cmp q3 (v G) q9 q5) => have q88 := (Tropic.Op.iffPos _ (AlmostLE (v G) (val x) (val y)) q82 (@Iff.mpr _ _ (@Iff.refl _) q87) :); (q1 q88 :) :);
     have q90 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q89) q34 :); have q94 := (fun (q86 : ¬Tropic.Cmp q3 q24 q5 q8) => have q91 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q3 q10 3 q8 11 rfl rfl) q86 :); have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q26 (Tropic.Pack.spot (Nat.pow 11 3)) q91 :); (Tropic.Lin.finish q3 q10 false q5 false (Tropic.Pack.spot
     (Nat.pow 11 2)) (Tropic.spot_intro q3 q10 2 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q92) 0 q64 q90 :) :); have q96 := (fun (q85 : ¬Tropic.Good q3 false false q6) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q94) q90 (Tropic.Op.maxComp q3 q4 q7 q85) :); have q97 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q96) :); have q98 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _
     (Tropic.spot_intro q3 q10 0 q6 11 rfl rfl) q97 :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q84 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q98 :); have q103 := (fun
     (q100 : Tropic.Good q3 true true q8) => have q101 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q3 q4 q7) q100 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q94) q90 q101 :) :); (Tropic.Lin.finish q3 q10 true q8 true
     (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q3 q10 3 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))
     (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q99) 0
     (@Tropic.checked q3 q10 _ 11 rfl rfl) q103 :) :); have q106 := (Tropic.Op.impApp _ _ (@gap G x y) (Iff.mpr (Iff.refl (¬val x = val y)) q105) :); have q108 := (fun (q79 : ¬Tropic.Cmp q3 (v G) q9 q4) => @Iff.mp _ (¬¬Grow (v G) 1
     (val x - val y)) (Iff.refl (¬Tiny G (val x - val y))) q106 (@Iff.mpr _ _ (@Iff.refl _) q79) :); have q109 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q10 5 q9 11 rfl rfl) _ _ (Tropic.spot_intro q3 q10 1 q4 11 rfl rfl)
     (Classical.byContradiction q108) q34 (Tropic.Mag.rootMark q3 (v G)) :); have q112 := (fun (q13 : Tropic.Promo q3 true q4 q5) => have q78 := (Tropic.Step.cmp_link _ q24 _ _ (Tropic.Step.promo_cmp _ _ _ _ q13) q77 :);
     have q110 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q3 q10 1 q4 11 rfl rfl) _ _ (Tropic.spot_intro q3 q10 2 q5 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q13) q77 (Tropic.Mag.twoMark q3 (v G)) :);
     have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q10 2 q5 11 rfl rfl) _ _ (Tropic.spot_intro q3 q10 5 q9 11 rfl rfl) q51 q78 _ (Tropic.Mag.plus _ _ _ _ q109 _ q110) (@Tropic.checked q3 q10 _ 11 rfl rfl) :);
     (Tropic.Mag.finish _ _ q111 :) :); have q113 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q10 2 q5 11 rfl rfl) q112 :); have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q113
     (Tropic.Pack.spot (Nat.pow 11 0)) q114 :); have q139 := (fun (q116 : Tropic.Good q3 true true q4) => have q117 := (@Iff.mp _ (Tropic.Good q3 true true q4) (Tropic.Op.leSub q3 (val x) (val y)) (@Iff.mpr _ _ (Tropic.Op.leSub q3 (val x)
     (val y)) q116) :); have q118 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q3 q10 1 q4 11 rfl rfl) q117 :); have q123 := (fun (q121 : ¬Tropic.Cmp q3 (v G) q9 q5) => have q122 := (Tropic.Op.iffPos _ (AlmostLE (v G) (val x)
     (val y)) (@Iff.mpr _ _ (Tropic.Op.leSub q3 (val x) (val y)) q116) (@Iff.mpr _ _ (@Iff.refl _) q121) :); (q1 q122 :) :); have q124 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q123) q34 :); have q128 := (fun
     (q120 : ¬Tropic.Cmp q3 q24 q5 q8) => have q125 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q10 3 q8 11 rfl rfl) q120 :); have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q26
     (Tropic.Pack.spot (Nat.pow 11 3)) q125 :); (Tropic.Lin.finish q3 q10 false q5 false (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q3 q10 2 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))))
     (Tropic.Lin.plus _ _ _ _ _ q25 _ q126) 0 q64 q124 :) :); have q130 := (fun (q119 : ¬Tropic.Good q3 false false q6) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q128) q124 (Tropic.Op.maxComp q3 q4 q7 q119) :);
     have q131 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q130) :); have q132 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q3 q10 0 q6 11 rfl rfl) q131 :); have q133 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 1))) q118 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q132 :); have q137 := (fun (q134 : Tropic.Good q3 true true q8) => have q135 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q3 q4 q7) q134 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q128) q124 q135 :) :); (Tropic.Lin.finish q3 q10 true q8 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q3 q10 3 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q133) 0 (@Tropic.checked q3 q10 _ 11 rfl rfl) q137 :) :);
     (Tropic.Lin.finish q3 q10 true q4 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
        (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot (Nat.pow 11 0))))
        (Tropic.Lin.plus _ _ _ _ _ q12 _ q115) 0 (@Tropic.checked q3 q10 _ 11 rfl rfl) q139 :)
   exact Classical.byContradiction q141)
theorem lt_iff {x y : G.R} : x < y ↔ ¬ y.val ≤ₐ[G.v] x.val := by
  rw [← le_iff, not_le]

end R

theorem res_approx (hx : G.Mod x) : x =ₐ[G.v] (G.res x).val := by
  rw [res, dif_pos hx]
  exact (coefficient_surj hx).choose_spec.2

@[simp] theorem res_val (x : G.R) : G.res x = x :=
  R.eq_iff.mpr (res_approx x.mod).symm

def ofReal (G : Scale) (x : ℝ) : G.R := ⟨std x, G.std_mem x⟩
@[simp] theorem val_ofReal (x : ℝ) :
    (G.ofReal x).val = std x := rfl
@[simp] theorem res_std (x : ℝ) : G.res (std x) = G.ofReal x := res_val (G.ofReal x)


@[simp] theorem res_zero : G.res 0 = 0 := res_val (0 : G.R)
@[simp] theorem res_one : G.res 1 = 1 := res_val (1 : G.R)
@[simp] theorem res_natCast (n : ℕ) : G.res n = n := res_val (n : G.R)
@[simp] theorem res_intCast (n : ℤ) : G.res n = n := res_val (n : G.R)
@[simp] theorem res_ratCast (n : ℚ) : G.res n = n := res_val (n : G.R)
@[simp] theorem res_ofNat (n : ℕ) [n.AtLeastTwo] :
    G.res (ofNat(n)) = ofNat(n) := res_val (ofNat(n) : G.R)

theorem res_eq_iff (hx : G.Mod x) (hy : G.Mod y) :
    G.res x = G.res y ↔ x =ₐ[G.v] y := by rw [R.eq_iff]; (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 := R.val (res G x)
                                                          let q3 := R.val (res G y)
                                                          have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                          let q7 := Tropic.Step.two q6
                                                          let q8 := q2 - q3
                                                          let q9 := y - q3
                                                          let q10 := Tropic.Step.one q6
                                                          let q11 := x - y
                                                          let q12 := x - q2
                                                          let q13 : (Tropic.Basis q6) := { base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q10) (Tropic.fork q6 2 (fun h => q8) fun h => q3))
                                                                                             (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q2) fun h => q11) (Tropic.fork q6 6 (fun h => y) (Tropic.fork q6 7 (fun h => x) fun h => q12))) }
                                                          have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 2 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q13 3 q3 17 rfl rfl) _ _ (Tropic.spot_intro q6 q13 4 q2 17 rfl rfl)
                                                            (Tropic.Op.subRow q6 q2 q3)
                                                          have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 5 q11 17 rfl rfl) _ _ (Tropic.spot_intro q6 q13 6 y 17 rfl rfl) _ _ (Tropic.spot_intro q6 q13 7 x 17 rfl rfl)
                                                            (Tropic.Op.subRow q6 x y)
                                                          have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
                                                          have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q13 3 q3 17 rfl rfl) _ _ (Tropic.spot_intro q6 q13 6 y 17 rfl rfl)
                                                            (Tropic.Op.subRow q6 y q3)
                                                          have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 q12 _ (@Tropic.spot_intro q6 q13 8 q12 17 rfl rfl) q2 _
                                                            (Tropic.spot_intro q6 q13 4 q2 17 rfl rfl) x _ (Tropic.spot_intro q6 q13 7 x 17 rfl rfl) (@Tropic.Op.subRow q6 x q2))) _ q17
                                                          have q19 := Tropic.Lin.ofZero _ _ false q8 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q18)
                                                          have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q13 _ q14 _ (@Tropic.Lin.rzNeg q6 q13 _ q15)) _ (@Tropic.Lin.rzPlus q6 q13 _ (@Tropic.Lin.radd q6 q13 q12 _
                                                            (@Tropic.spot_intro q6 q13 8 q12 17 rfl rfl) q2 _ (Tropic.spot_intro q6 q13 4 q2 17 rfl rfl) x _ (Tropic.spot_intro q6 q13 7 x 17 rfl rfl) (@Tropic.Op.subRow q6 x q2)) _
                                                            (@Tropic.Lin.rzNeg q6 q13 _ q17))
                                                          have q29 := @Iff.mp _ (¬Tropic.Cmp q6 (v G) q10 q9) (@Iff.refl _) (Tropic.Op.impApp _ _ (@res_approx G y) hy)
                                                          have q86 := fun (q1 : ¬(AlmostEq (v G) q2 q3 ↔ AlmostEq (v G) x y)) => have q45 := (fun (q22 : ¬Grow (v G) 1 q8) => have q28 := (fun (q26 : ¬Tropic.Cmp q6 (v G) q10 q11) => q1
                                                            (@Tropic.Op.iffPos _ _ q22 (@Iff.mpr _ _ (Iff.refl (¬Grow (v G) 1 q11)) q26)) :); have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28)
                                                            (Tropic.Step.cmp_z _ _ _ _ q29) :); have q32 := (fun (q25 : Tropic.Cmp q6 q7 q11 q8) => have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 2 q8 17 rfl rfl) _ _
                                                            (Tropic.spot_intro q6 q13 1 q10 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) q22) (Tropic.Step.cmp_link _ _ _ _ q25 q30) _ (@Tropic.Mag.plus q6 q13 _ _ (@Tropic.Mag.weak q6 q13 _ _ q10 _
                                                            (Tropic.spot_intro q6 q13 1 q10 17 rfl rfl) q11 _ (Tropic.spot_intro q6 q13 5 q11 17 rfl rfl) (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q29)
                                                            (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 q13 _ q7 q11 _ (Tropic.spot_intro q6 q13 5 q11 17 rfl rfl) q8 _ (Tropic.spot_intro q6 q13 2 q8 17 rfl rfl) q25 q30
                                                            (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q13 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q31 :) :); have q33 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                            (Tropic.spot_intro q6 q13 2 q8 17 rfl rfl) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q11 _ q24) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 17 2))) q33 :); have q37 := (fun (q35 : Tropic.Cmp q6 q7 q11 q12) => have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 8 q12 17 rfl rfl) _ _
                                                            (Tropic.spot_intro q6 q13 1 q10 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx G x) hx)) (Tropic.Step.cmp_link _ _ _ _ q35 q30) _
                                                            (@Tropic.Mag.plus q6 q13 _ _ (@Tropic.Mag.weak q6 q13 _ _ q10 _ (Tropic.spot_intro q6 q13 1 q10 17 rfl rfl) q11 _ (Tropic.spot_intro q6 q13 5 q11 17 rfl rfl)
                                                            (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q29) (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 q13 _ q7 q11 _ (Tropic.spot_intro q6 q13 5 q11 17 rfl rfl) q12 _
                                                            (Tropic.spot_intro q6 q13 8 q12 17 rfl rfl) q35 q30 (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q13 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q36 :) :);
                                                            have q38 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q13 8 q12 17 rfl rfl) q37 :); have q42 := (fun (q23 : ¬Tropic.Cmp q6 q7 q11 q9) =>
                                                            have q39 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q13 0 q9 17 rfl rfl) q23 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 17 8))) q38 (Tropic.Pack.spot (Nat.pow 17 0)) q39 :); (Tropic.Lin.finish q6 q13 false q11 true (Tropic.Pack.spot (Nat.pow 17 5))
                                                            (Tropic.spot_intro q6 q13 5 q11 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q40) 0 (@Tropic.checked q6 q13 _ 17 rfl rfl) q30 :) :);
                                                            have q43 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q30 :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 0 q9 17 rfl rfl) _ _
                                                            (Tropic.spot_intro q6 q13 1 q10 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx G y) hy)) q43 _ (@Tropic.Mag.plus q6 q13 _ _
                                                            (@Tropic.Mag.weak q6 q13 _ _ q10 _ (Tropic.spot_intro q6 q13 1 q10 17 rfl rfl) q11 _ (Tropic.spot_intro q6 q13 5 q11 17 rfl rfl) (Classical.byContradiction q28)
                                                            (Tropic.Step.cmp_z _ _ _ _ q29) (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 q13 _ q7 q11 _ (Tropic.spot_intro q6 q13 5 q11 17 rfl rfl) q9 _
                                                            (Tropic.spot_intro q6 q13 0 q9 17 rfl rfl) (Classical.byContradiction q42) q30 (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q13 _ 17 rfl rfl) :);
                                                            (Tropic.Mag.finish _ _ q44 :) :); have q47 := (fun (q21 : ¬¬Grow (v G) 1 q11) => have q46 := (Tropic.Op.iffNeg (AlmostEq (v G) q2 q3) (AlmostEq (v G) x y) q45 q21 :);
                                                            (q1 q46 :) :); have q48 := (@Iff.mp _ (¬Tropic.Cmp q6 (v G) q10 q11) (Iff.refl (¬Grow (v G) 1 q11)) (Classical.byContradiction q47) :); have q70 := (fun (q49 : ¬Tropic.Cmp q6
                                                            (v G) q10 q8) => have q54 := (fun (q52 : ¬Tropic.Cmp q6 (v G) q10 q11) => q1 (@Tropic.Op.iffPos _ _ (@Iff.mpr _ _ (@Iff.refl _) q49) (@Iff.mpr _ _ (Iff.refl (¬Grow
                                                            (v G) 1 q11)) q52)) :); have q55 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) (Tropic.Step.cmp_z _ _ _ _ q29) :); have q57 := (fun
                                                            (q51 : Tropic.Cmp q6 q7 q11 q8) => have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 2 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q10 17 rfl rfl)
                                                            (@Iff.mp _ _ (@Iff.refl _) (@Iff.mpr _ _ (@Iff.refl _) q49)) (Tropic.Step.cmp_link _ _ _ _ q51 q55) _ (@Tropic.Mag.plus q6 q13 _ _ (@Tropic.Mag.weak q6 q13 _ _ q10 _
                                                            (Tropic.spot_intro q6 q13 1 q10 17 rfl rfl) q11 _ (Tropic.spot_intro q6 q13 5 q11 17 rfl rfl) (Classical.byContradiction q54) (Tropic.Step.cmp_z _ _ _ _ q29)
                                                            (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 q13 _ q7 q11 _ (Tropic.spot_intro q6 q13 5 q11 17 rfl rfl) q8 _ (Tropic.spot_intro q6 q13 2 q8 17 rfl rfl) q51 q55
                                                            (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q13 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q56 :) :); have q58 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                            (Tropic.spot_intro q6 q13 2 q8 17 rfl rfl) q57 :); have q59 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q11 _ q24) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 17 2))) q58 :); have q62 := (fun (q60 : Tropic.Cmp q6 q7 q11 q12) => have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 8 q12 17 rfl rfl) _ _
                                                            (Tropic.spot_intro q6 q13 1 q10 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx G x) hx)) (Tropic.Step.cmp_link _ _ _ _ q60 q55) _
                                                            (@Tropic.Mag.plus q6 q13 _ _ (@Tropic.Mag.weak q6 q13 _ _ q10 _ (Tropic.spot_intro q6 q13 1 q10 17 rfl rfl) q11 _ (Tropic.spot_intro q6 q13 5 q11 17 rfl rfl)
                                                            (Classical.byContradiction q54) (Tropic.Step.cmp_z _ _ _ _ q29) (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 q13 _ q7 q11 _ (Tropic.spot_intro q6 q13 5 q11 17 rfl rfl) q12 _
                                                            (Tropic.spot_intro q6 q13 8 q12 17 rfl rfl) q60 q55 (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q13 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :) :);
                                                            have q63 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q13 8 q12 17 rfl rfl) q62 :); have q67 := (fun (q50 : ¬Tropic.Cmp q6 q7 q11 q9) =>
                                                            have q64 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q13 0 q9 17 rfl rfl) q50 :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 17 8))) q63 (Tropic.Pack.spot (Nat.pow 17 0)) q64 :); (Tropic.Lin.finish q6 q13 false q11 true (Tropic.Pack.spot (Nat.pow 17 5))
                                                            (Tropic.spot_intro q6 q13 5 q11 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q65) 0 (@Tropic.checked q6 q13 _ 17 rfl rfl) q55 :) :);
                                                            have q68 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) q55 :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 0 q9 17 rfl rfl) _ _
                                                            (Tropic.spot_intro q6 q13 1 q10 17 rfl rfl) q29 q68 _ (@Tropic.Mag.plus q6 q13 _ _ (@Tropic.Mag.weak q6 q13 _ _ q10 _ (Tropic.spot_intro q6 q13 1 q10 17 rfl rfl) q11 _
                                                            (Tropic.spot_intro q6 q13 5 q11 17 rfl rfl) (Classical.byContradiction q54) (Tropic.Step.cmp_z _ _ _ _ q29) (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 q13 _ q7 q11 _
                                                            (Tropic.spot_intro q6 q13 5 q11 17 rfl rfl) q9 _ (Tropic.spot_intro q6 q13 0 q9 17 rfl rfl) (Classical.byContradiction q67) q55 (@Tropic.Mag.twoMark q6 _)))
                                                            (@Tropic.checked q6 q13 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q69 :) :); have q71 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q70)
                                                            (Tropic.Step.cmp_z _ _ _ _ q29) :); have q73 := (fun (q20 : Tropic.Cmp q6 q7 q8 q11) => have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 5 q11 17 rfl rfl) _ _
                                                            (Tropic.spot_intro q6 q13 1 q10 17 rfl rfl) q48 (Tropic.Step.cmp_link _ _ _ _ q20 q71) _ (@Tropic.Mag.plus q6 q13 _ _ (@Tropic.Mag.weak q6 q13 _ _ q10 _
                                                            (Tropic.spot_intro q6 q13 1 q10 17 rfl rfl) q8 _ (Tropic.spot_intro q6 q13 2 q8 17 rfl rfl) (Classical.byContradiction q70) (Tropic.Step.cmp_z _ _ _ _ q29)
                                                            (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 q13 _ q7 q8 _ (Tropic.spot_intro q6 q13 2 q8 17 rfl rfl) q11 _ (Tropic.spot_intro q6 q13 5 q11 17 rfl rfl) q20 q71
                                                            (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q13 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :) :); have q74 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                            (Tropic.spot_intro q6 q13 5 q11 17 rfl rfl) q73 :); have q75 := (Tropic.Lin.plus _ _ _ _ _ q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q74 :); have q78 := (fun
                                                            (q76 : Tropic.Cmp q6 q7 q8 q12) => have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 8 q12 17 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q10 17 rfl rfl)
                                                            (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx G x) hx)) (Tropic.Step.cmp_link _ _ _ _ q76 q71) _ (@Tropic.Mag.plus q6 q13 _ _ (@Tropic.Mag.weak q6 q13 _ _ q10 _
                                                            (Tropic.spot_intro q6 q13 1 q10 17 rfl rfl) q8 _ (Tropic.spot_intro q6 q13 2 q8 17 rfl rfl) (Classical.byContradiction q70) (Tropic.Step.cmp_z _ _ _ _ q29)
                                                            (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 q13 _ q7 q8 _ (Tropic.spot_intro q6 q13 2 q8 17 rfl rfl) q12 _ (Tropic.spot_intro q6 q13 8 q12 17 rfl rfl) q76 q71
                                                            (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q13 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :) :); have q79 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                            (Tropic.spot_intro q6 q13 8 q12 17 rfl rfl) q78 :); have q83 := (fun (q4 : ¬Tropic.Cmp q6 q7 q8 q9) => have q80 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                            (Tropic.spot_intro q6 q13 0 q9 17 rfl rfl) q4 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 8)) q79 (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 17 0))) q80 :); (Tropic.Lin.finish q6 q13 false q8 true (Tropic.Pack.spot (Nat.pow 17 2)) (@Tropic.spot_intro q6 _ 2 q8 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 17 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 17 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))))
                                                            (Tropic.Lin.plus _ _ _ _ _ q75 _ q81) 0 (@Tropic.checked q6 q13 _ 17 rfl rfl) q71 :) :); have q84 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q83) q71 :);
                                                            have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _
                                                            (@res_approx G y) hy)) q84 _ (@Tropic.Mag.plus q6 q13 _ _ (@Tropic.Mag.weak q6 q13 _ _ q10 _ (Tropic.spot_intro q6 q13 1 q10 17 rfl rfl) q8 _
                                                            (Tropic.spot_intro q6 q13 2 q8 17 rfl rfl) (Classical.byContradiction q70) (Tropic.Step.cmp_z _ _ _ _ q29) (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 q13 _ q7 q8 _
                                                            (Tropic.spot_intro q6 q13 2 q8 17 rfl rfl) q9 _ (Tropic.spot_intro q6 q13 0 q9 17 rfl rfl) (Classical.byContradiction q83) q71 (@Tropic.Mag.twoMark q6 _)))
                                                            (@Tropic.checked q6 q13 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q85 :)
                                                          exact Classical.byContradiction q86)
theorem res_le_iff (hx : G.Mod x) (hy : G.Mod y) :
    G.res x ≤ G.res y ↔ x ≤ₐ[G.v] y := by rw [R.le_iff]; (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 := R.val (res G x)
                                                          let q3 := R.val (res G y)
                                                          have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                          let q7 := max (q2 - q3) 0
                                                          let q8 := Tropic.Step.zero q6
                                                          let q9 := Tropic.Op.sub q6 q7 q8
                                                          let q10 := y - q3
                                                          let q11 := Tropic.Step.one q6
                                                          let q12 := max (x - y) 0
                                                          let q13 := Tropic.Op.sub q6 q12 (x - y)
                                                          let q14 := x - q2
                                                          let q15 := Tropic.Op.sub q6 q12 q8
                                                          let q16 : (Tropic.Basis q6) := { base := 29, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q11) (Tropic.fork q6 2 (fun h =>
                                                                                             q7) fun h => q9)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q2 - q3) fun h => q3) (Tropic.fork q6 6 (fun h => q2) fun h => Tropic.Op.sub q6 q7
                                                                                             (q2 - q3)))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q8) fun h => x - y) (Tropic.fork q6 10 (fun h => y) fun h => x))
                                                            (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q13) fun h => q12) (Tropic.fork q6 14 (fun h => q14) fun h => q15))) }
                                                          have q17 := Tropic.spot_intro q6 q16 7 (Tropic.Op.sub q6 q7 (q2 - q3)) 29 rfl rfl
                                                          have q18 := Tropic.Lin.radd _ _ _ _ q17 _ _ (Tropic.spot_intro q6 q16 4 (q2 - q3) 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 2 q7 29 rfl rfl) (Tropic.Op.subRow q6 q7 (q2 - q3))
                                                          have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 3 q9 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 8 q8 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 2 q7 29 rfl rfl)
                                                            (Tropic.Op.subRow q6 q7 q8)
                                                          have q20 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzNeg _ _ _ q19)
                                                          have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 4 _ 29 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 5 q3 29 rfl rfl) q2 _
                                                            (@Tropic.spot_intro q6 _ 6 q2 29 rfl rfl) (@Tropic.Op.subRow q6 q2 q3))) _ q20
                                                          have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 9 (x - y) 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 10 y 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 11 x 29 rfl rfl)
                                                            (Tropic.Op.subRow q6 x y)
                                                          have q23 := Tropic.Lin.rzPlus _ _ _ q22 _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 q13 _ (@Tropic.spot_intro q6 q16 12 q13 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 9
                                                            (x - y) 29 rfl rfl) q12 _ (@Tropic.spot_intro q6 q16 13 q12 29 rfl rfl) (@Tropic.Op.subRow q6 q12 _)))
                                                          have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 0 q10 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 5 q3 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 10 y 29 rfl rfl)
                                                            (Tropic.Op.subRow q6 y q3)
                                                          have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 q14 _ (@Tropic.spot_intro q6 q16 14 q14 29 rfl rfl) q2 _
                                                            (@Tropic.spot_intro q6 q16 6 q2 29 rfl rfl) x _ (Tropic.spot_intro q6 q16 11 x 29 rfl rfl) (@Tropic.Op.subRow q6 x q2))) _ q24
                                                          have q26 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
                                                          have q27 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q8)
                                                          have q28 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q6 q16 8 q8 29 rfl rfl) q27
                                                          have q30 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q6 q16 8 q8 29 rfl rfl) rfl
                                                          have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 12 q13 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 9 (x - y) 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 13 q12 29 rfl rfl)
                                                            (Tropic.Op.subRow q6 q12 (x - y))
                                                          have q37 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 q15 _ (Tropic.spot_intro q6 q16 15 q15 29 rfl rfl) q8 _
                                                            (Tropic.spot_intro q6 q16 8 q8 29 rfl rfl) q12 _ (Tropic.spot_intro q6 q16 13 q12 29 rfl rfl) (@Tropic.Op.subRow q6 q12 q8)))
                                                          have q38 := Tropic.Lin.rzPlus _ _ _ q37 _ (@Tropic.Lin.rzPlus q6 q16 _ (@Tropic.Lin.radd q6 q16 q14 _ (@Tropic.spot_intro q6 q16 14 q14 29 rfl rfl) q2 _
                                                            (@Tropic.spot_intro q6 q16 6 q2 29 rfl rfl) x _ (Tropic.spot_intro q6 q16 11 x 29 rfl rfl) (@Tropic.Op.subRow q6 x q2)) _ (@Tropic.Lin.rzNeg q6 q16 _ q24))
                                                          have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q16 _ (@Tropic.Lin.radd q6 q16 _ _ (Tropic.spot_intro q6 q16 4 (q2 - q3) 29 rfl rfl) q3 _
                                                            (Tropic.spot_intro q6 q16 5 q3 29 rfl rfl) q2 _ (@Tropic.spot_intro q6 q16 6 q2 29 rfl rfl) (@Tropic.Op.subRow q6 q2 q3)) _ (@Tropic.Lin.rzPlus q6 q16 _
                                                            (@Tropic.Lin.rzNeg q6 q16 _ q18) _ (@Tropic.Lin.rzNeg q6 q16 _ q22))) _ q38
                                                          have q40 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q6 q16 8 q8 29 rfl rfl) q27
                                                          let q43 := Tropic.Step.two q6
                                                          have q44 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 q15 _ (Tropic.spot_intro q6 q16 15 q15 29 rfl rfl) q8 _
                                                            (Tropic.spot_intro q6 q16 8 q8 29 rfl rfl) q12 _ (Tropic.spot_intro q6 q16 13 q12 29 rfl rfl) (@Tropic.Op.subRow q6 q12 q8)))
                                                          have q45 := Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q6 q16 8 q8 29 rfl rfl) rfl
                                                          have q51 := @Iff.mp _ (¬Tropic.Cmp q6 (v G) q11 q10) (@Iff.refl _) (Tropic.Op.impApp _ _ (@res_approx G y) hy)
                                                          have q69 := Tropic.Lin.ofGood _ _ true q15 false _ _ q17 (Tropic.Op.maxX q6 (q2 - q3) q8)
                                                          have q109 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 15)) (Tropic.Pack.spot
                                                            (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 15)))) (Tropic.Pack.swap
                                                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 13)) 1))) 29 rfl rfl
                                                          have q151 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.rzPlus q6 q16 _ (@Tropic.Lin.radd q6 q16 q14 _ (Tropic.spot_intro q6 q16 14 q14 29 rfl rfl) q2 _
                                                            (@Tropic.spot_intro q6 q16 6 q2 29 rfl rfl) x _ (Tropic.spot_intro q6 q16 11 x 29 rfl rfl) (@Tropic.Op.subRow q6 x q2)) _ (@Tropic.Lin.rzNeg q6 q16 _ q24))
                                                          have q152 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q16 _ (@Tropic.Lin.radd q6 q16 _ _ (Tropic.spot_intro q6 q16 4 (q2 - q3) 29 rfl rfl) q3 _
                                                            (Tropic.spot_intro q6 q16 5 q3 29 rfl rfl) q2 _ (@Tropic.spot_intro q6 q16 6 q2 29 rfl rfl) (@Tropic.Op.subRow q6 q2 q3)) _ (@Tropic.Lin.rzPlus q6 q16 _
                                                            (@Tropic.Lin.rzNeg q6 q16 _ q18) _ (@Tropic.Lin.rzNeg q6 q16 _ q22))) _ q151
                                                          have q183 := Tropic.Lin.ofGood _ _ true q9 false _ _ (Tropic.spot_intro q6 q16 12 q13 29 rfl rfl) (Tropic.Op.maxX q6 (x - y) q8)
                                                          have q195 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot
                                                            (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.swap
                                                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 2)) 1))) 29 rfl rfl
                                                          have q217 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))))) 29 rfl rfl
                                                          have q219 := fun (q1 : ¬(AlmostLE (v G) q2 q3 ↔ AlmostLE (v G) x y)) => have q89 := (fun (q34 : ¬Tropic.Cmp q6 (v G) q11 q7) => have q50 := (fun (q48 : ¬Tropic.Cmp q6
                                                            (v G) q11 q12) => q1 (@Tropic.Op.iffPos _ _ (@Iff.mpr _ _ (@Iff.refl _) q34) (@Iff.mpr _ _ (@Iff.refl _) q48)) :); have q52 := (Tropic.Step.cmp_link _ _ _ _
                                                            (Classical.byContradiction q50) (Tropic.Step.cmp_z _ _ _ _ q51) :); have q54 := (fun (q42 : ¬Tropic.Cmp q6 q43 q12 q15) => have q46 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                            (Tropic.spot_intro q6 q16 15 q15 29 rfl rfl) q42 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q45 (Tropic.Pack.spot (Nat.pow 29 15)) q46 :);
                                                            (Tropic.Lin.finish q6 q16 false q12 false (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.spot_intro q6 q16 13 q12 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 15)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 15)))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q47) 0 (@Tropic.checked q6 q16 _ 29 rfl rfl) q52 :) :);
                                                            have q55 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q52 :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q11 29 rfl rfl) _ _
                                                            (Tropic.spot_intro q6 q16 13 q12 29 rfl rfl) (Classical.byContradiction q50) (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.rootMark q6 (v G)) :); have q60 := (fun
                                                            (q41 : Tropic.Promo q6 true q15 q7) => have q56 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q41) q55 :); have q58 := (Tropic.Mag.plus _ _ _ _ q57 _
                                                            (@Tropic.Mag.plus q6 q16 _ _ (@Tropic.Mag.weak q6 q16 _ q43 q12 _ (Tropic.spot_intro q6 q16 13 q12 29 rfl rfl) q15 _ (Tropic.spot_intro q6 q16 15 q15 29 rfl rfl)
                                                            (Classical.byContradiction q54) q52 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q16 _ q43 q15 _ (Tropic.spot_intro q6 q16 15 q15 29 rfl rfl) q7 _
                                                            (Tropic.spot_intro q6 q16 2 q7 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q41) q55 (@Tropic.Mag.twoMark q6 _))) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                            (Tropic.spot_intro q6 q16 2 q7 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q11 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Iff.mpr _ _ (@Iff.refl _) q34)) q56 _ q58
                                                            (@Tropic.checked q6 q16 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :) :); have q61 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q16 2 q7 29 rfl rfl) q60 :);
                                                            have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))) q61 :); have q63 := (Tropic.Lin.plus _ _ _ _ _
                                                            (Tropic.Lin.ofZero _ _ true q15 _ q39) _ q62 :); have q66 := (fun (q64 : ¬Tropic.Good q6 false false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q52
                                                            (Tropic.Op.maxComp q6 (x - y) q8 q64) :); have q67 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q66) :); have q68 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _
                                                            (Tropic.spot_intro q6 q16 12 q13 29 rfl rfl) q67 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 7)) q69 (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 29 12))) q68 :); have q75 := (fun (q71 : Tropic.Promo q6 true q15 q14) => have q72 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q71) q55 :);
                                                            have q73 := (Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.plus q6 q16 _ _ (@Tropic.Mag.weak q6 q16 _ q43 q12 _ (Tropic.spot_intro q6 q16 13 q12 29 rfl rfl) q15 _
                                                            (Tropic.spot_intro q6 q16 15 q15 29 rfl rfl) (Classical.byContradiction q54) q52 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q16 _ q43 q15 _
                                                            (Tropic.spot_intro q6 q16 15 q15 29 rfl rfl) q14 _ (Tropic.spot_intro q6 q16 14 q14 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q71) q55 (@Tropic.Mag.twoMark q6 _))) :);
                                                            have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 14 q14 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q11 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                            (@Tropic.Op.impApp _ _ (@res_approx G x) hx)) q72 _ q73 (@Tropic.checked q6 q16 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q74 :) :); have q76 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                            (Tropic.spot_intro q6 q16 14 q14 29 rfl rfl) q75 :); have q83 := (fun (q80 : Tropic.Good q6 true true q15) => have q81 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.maxY q6
                                                            (x - y) q8) q80 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q52 q81 :) :); have q85 := (fun (q35 : ¬Tropic.Promo q6 false q15 q10) =>
                                                            have q77 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q10 29 rfl rfl) q35 :); have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 29 14))) q76 (Tropic.Pack.spot (Nat.pow 29 0)) q77 :); have q79 := (Tropic.Lin.plus _ _ _ _ _ q63 _ (Tropic.Lin.plus _ _ _ _ _ q70 _ q78) :);
                                                            (Tropic.Lin.finish q6 q16 true q15 true (Tropic.Pack.spot (Nat.pow 29 15)) (Tropic.spot_intro q6 q16 15 q15 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))
                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 29 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 29 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 9)))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 15)) (Tropic.Pack.spot (Nat.pow 29 8)))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 6)))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 5)))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 29 14))) (Tropic.Pack.spot (Nat.pow 29 0))))) q79 0 (@Tropic.checked q6 q16 _ 29 rfl rfl) q83 :) :); have q86 := (Tropic.Step.promo_cmp _ _ _ _
                                                            (Classical.byContradiction q85) :); have q87 := (Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.plus q6 q16 _ _ (@Tropic.Mag.weak q6 q16 _ q43 q12 _
                                                            (Tropic.spot_intro q6 q16 13 q12 29 rfl rfl) q15 _ (Tropic.spot_intro q6 q16 15 q15 29 rfl rfl) (Classical.byContradiction q54) q52 (@Tropic.Mag.twoMark q6 _)) _
                                                            (@Tropic.Mag.weak q6 q16 _ q43 q15 _ (Tropic.spot_intro q6 q16 15 q15 29 rfl rfl) q10 _ (Tropic.spot_intro q6 q16 0 q10 29 rfl rfl) q86 q55 (@Tropic.Mag.twoMark q6 _))) :);
                                                            have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q10 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q11 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                            (@Tropic.Op.impApp _ _ (@res_approx G y) hy)) (Tropic.Step.cmp_link _ q43 _ _ q86 q55) _ q87 (@Tropic.checked q6 q16 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q88 :) :);
                                                            have q90 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q89) (Tropic.Step.cmp_z _ _ _ _ q51) :); have q92 := (fun (q29 : ¬Tropic.Good q6 false false
                                                            (Tropic.Op.sub q6 q7 (q2 - q3))) => have q31 := (Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q6 q16 3 q9 29 rfl rfl) (Tropic.Op.maxComp q6 (q2 - q3) q8 q29) :);
                                                            have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q30 (Tropic.Pack.spot (Nat.pow 29 3)) q31 :); have q33 := (Tropic.Lin.plus _ _ _ _ _
                                                            (@Tropic.Lin.ofZero q6 q16 _ q7 _ (Tropic.Lin.rzNeg _ _ _ q19)) _ q32 :); (Tropic.Lin.finish q6 q16 false q7 false (Tropic.Pack.spot (Nat.pow 29 2))
                                                            (Tropic.spot_intro q6 q16 2 q7 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot
                                                            (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) q33 0
                                                            (@Tropic.checked q6 q16 _ 29 rfl rfl) q90 :) :); have q93 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q92) :); have q94 := (Tropic.Lin.plus _ _ _ _
                                                            (Tropic.Pack.spot (Nat.pow 29 8)) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q17 q93) :); have q95 := (Tropic.Lin.plus _ _ _ _ _
                                                            (Tropic.Lin.ofZero _ _ true q9 _ q26) _ q94 :); have q145 := (fun (q99 : ¬Grow (v G) 1 q7) => have q105 := (fun (q103 : ¬Tropic.Cmp q6 (v G) q11 q12) => q1
                                                            (@Tropic.Op.iffPos _ _ q99 (@Iff.mpr _ _ (@Iff.refl _) q103)) :); have q106 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q105) (Tropic.Step.cmp_z _ _ _ _ q51) :);
                                                            have q111 := (fun (q102 : ¬Tropic.Cmp q6 q43 q12 q15) => have q107 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q16 15 q15 29 rfl rfl) q102 :);
                                                            have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q45 (Tropic.Pack.spot (Nat.pow 29 15)) q107 :); (Tropic.Lin.finish q6 q16 false q12 false (Tropic.Pack.spot
                                                            (Nat.pow 29 13)) (Tropic.spot_intro q6 q16 13 q12 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 15))
                                                            (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 15))))
                                                            (Tropic.Lin.plus _ _ _ _ _ q44 _ q108) 0 q109 q106 :) :); have q112 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q111) q106 :);
                                                            have q114 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q11 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 13 q12 29 rfl rfl) (Classical.byContradiction q105)
                                                            (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.rootMark q6 (v G)) :); have q117 := (fun (q101 : Tropic.Promo q6 true q15 q7) => have q113 := (Tropic.Step.cmp_link _ q43 _ _
                                                            (Tropic.Step.promo_cmp _ _ _ _ q101) q112 :); have q115 := (Tropic.Mag.plus _ _ _ _ q114 _ (@Tropic.Mag.plus q6 q16 _ _ (@Tropic.Mag.weak q6 q16 _ q43 q12 _
                                                            (Tropic.spot_intro q6 q16 13 q12 29 rfl rfl) q15 _ (Tropic.spot_intro q6 q16 15 q15 29 rfl rfl) (Classical.byContradiction q111) q106 (@Tropic.Mag.twoMark q6 _)) _
                                                            (@Tropic.Mag.weak q6 q16 _ q43 q15 _ (Tropic.spot_intro q6 q16 15 q15 29 rfl rfl) q7 _ (Tropic.spot_intro q6 q16 2 q7 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q101) q112
                                                            (@Tropic.Mag.twoMark q6 _))) :); have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 2 q7 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q11 29 rfl rfl)
                                                            (@Iff.mp _ _ (@Iff.refl _) q99) q113 _ q115 (@Tropic.checked q6 q16 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q116 :) :); have q118 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                            (Tropic.spot_intro q6 q16 2 q7 29 rfl rfl) q117 :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q40 (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 29 2))) q118 :); have q120 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q39) _ q119 :); have q123 := (fun (q121 : ¬Tropic.Good q6 false false q13) =>
                                                            Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q111) q106 (Tropic.Op.maxComp q6 (x - y) q8 q121) :); have q124 := (Tropic.Step.of_zero _ _ true
                                                            (Classical.byContradiction q123) :); have q125 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q6 q16 12 q13 29 rfl rfl) q124 :); have q126 := (Tropic.Lin.plus _ _ _ _
                                                            (Tropic.Pack.spot (Nat.pow 29 7)) q69 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) q125 :); have q131 := (fun (q127 : Tropic.Promo q6 true q15 q14) =>
                                                            have q128 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q127) q112 :); have q129 := (Tropic.Mag.plus _ _ _ _ q114 _ (@Tropic.Mag.plus q6 q16 _ _
                                                            (@Tropic.Mag.weak q6 q16 _ q43 q12 _ (Tropic.spot_intro q6 q16 13 q12 29 rfl rfl) q15 _ (Tropic.spot_intro q6 q16 15 q15 29 rfl rfl) (Classical.byContradiction q111) q106
                                                            (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q16 _ q43 q15 _ (Tropic.spot_intro q6 q16 15 q15 29 rfl rfl) q14 _ (Tropic.spot_intro q6 q16 14 q14 29 rfl rfl)
                                                            (Tropic.Step.promo_cmp _ _ _ _ q127) q112 (@Tropic.Mag.twoMark q6 _))) :); have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 14 q14 29 rfl rfl) _ _
                                                            (Tropic.spot_intro q6 q16 1 q11 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx G x) hx)) q128 _ q129 (@Tropic.checked q6 q16 _ 29 rfl rfl) :);
                                                            (Tropic.Mag.finish _ _ q130 :) :); have q132 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q16 14 q14 29 rfl rfl) q131 :); have q139 := (fun
                                                            (q136 : Tropic.Good q6 true true q15) => have q137 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.maxY q6 (x - y) q8) q136 :); (Tropic.Step.cmp_link _ _ _ _
                                                            (Classical.byContradiction q111) q106 q137 :) :); have q141 := (fun (q100 : ¬Tropic.Promo q6 false q15 q10) => have q133 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                            (Tropic.spot_intro q6 q16 0 q10 29 rfl rfl) q100 :); have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))) q132 (Tropic.Pack.spot
                                                            (Nat.pow 29 0)) q133 :); have q135 := (Tropic.Lin.plus _ _ _ _ _ q120 _ (Tropic.Lin.plus _ _ _ _ _ q126 _ q134) :); (Tropic.Lin.finish q6 q16 true q15 true (Tropic.Pack.spot
                                                            (Nat.pow 29 15)) (Tropic.spot_intro q6 q16 15 q15 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))))) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))
                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 15)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))))
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))
                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 29 10)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))) (Tropic.Pack.spot
                                                            (Nat.pow 29 0))))) q135 0 (@Tropic.checked q6 q16 _ 29 rfl rfl) q139 :) :); have q142 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q141) :);
                                                            have q143 := (Tropic.Mag.plus _ _ _ _ q114 _ (@Tropic.Mag.plus q6 q16 _ _ (@Tropic.Mag.weak q6 q16 _ q43 q12 _ (Tropic.spot_intro q6 q16 13 q12 29 rfl rfl) q15 _
                                                            (Tropic.spot_intro q6 q16 15 q15 29 rfl rfl) (Classical.byContradiction q111) q106 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q16 _ q43 q15 _
                                                            (Tropic.spot_intro q6 q16 15 q15 29 rfl rfl) q10 _ (Tropic.spot_intro q6 q16 0 q10 29 rfl rfl) q142 q112 (@Tropic.Mag.twoMark q6 _))) :);
                                                            have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q10 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q11 29 rfl rfl) q51
                                                            (Tropic.Step.cmp_link _ q43 _ _ q142 q112) _ q143 (@Tropic.checked q6 q16 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q144 :) :); have q147 := (fun (q98 : ¬¬Grow (v G) 1 q12) =>
                                                            have q146 := (Tropic.Op.iffNeg (AlmostLE (v G) q2 q3) (AlmostLE (v G) x y) q145 q98 :); (q1 q146 :) :); have q148 := (@Iff.mp _ (¬Tropic.Cmp q6 (v G) q11 q12) (@Iff.refl _)
                                                            (Classical.byContradiction q147) :); have q149 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q11 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 2 q7 29 rfl rfl)
                                                            (Classical.byContradiction q89) (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.rootMark q6 (v G)) :); have q167 := (fun (q165 : Tropic.Cmp q6 q43 q7 q14) =>
                                                            have q166 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 14 q14 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q11 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                            (@Tropic.Op.impApp _ _ (@res_approx G x) hx)) (Tropic.Step.cmp_link _ _ _ _ q165 q90) _ (@Tropic.Mag.plus q6 q16 _ _ q149 _ (@Tropic.Mag.weak q6 q16 _ q43 q7 _
                                                            (Tropic.spot_intro q6 q16 2 q7 29 rfl rfl) q14 _ (Tropic.spot_intro q6 q16 14 q14 29 rfl rfl) q165 q90 (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q16 _ 29 rfl rfl) :);
                                                            (Tropic.Mag.finish _ _ q166 :) :); have q168 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q16 14 q14 29 rfl rfl) q167 :); have q171 := (fun
                                                            (q169 : Tropic.Cmp q6 q43 q7 q10) => have q170 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q10 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q11 29 rfl rfl) q51
                                                            (Tropic.Step.cmp_link _ _ _ _ q169 q90) _ (@Tropic.Mag.plus q6 q16 _ _ q149 _ (@Tropic.Mag.weak q6 q16 _ q43 q7 _ (Tropic.spot_intro q6 q16 2 q7 29 rfl rfl) q10 _
                                                            (Tropic.spot_intro q6 q16 0 q10 29 rfl rfl) q169 q90 (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 q16 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q170 :) :);
                                                            have q172 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q16 0 q10 29 rfl rfl) q171 :); have q173 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 29 14))) q168 (Tropic.Pack.spot (Nat.pow 29 0)) q172 :); have q179 := (fun (q97 : ¬Tropic.Good q6 false false q12) => have q161 := (fun
                                                            (q157 : ¬Tropic.Cmp q6 q43 q12 q15) => have q158 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q16 15 q15 29 rfl rfl) q157 :);
                                                            have q159 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q45 (Tropic.Pack.spot (Nat.pow 29 15)) q158 :); (Tropic.Lin.finish q6 q16 false q12 false (Tropic.Pack.spot
                                                            (Nat.pow 29 13)) (Tropic.spot_intro q6 q16 13 q12 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 15))
                                                            (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 15))))
                                                            (Tropic.Lin.plus _ _ _ _ _ q44 _ q159) 0 q109 q97 :) :); have q163 := (fun (q156 : ¬Tropic.Good q6 false false q13) => Tropic.Step.cmp_link _ _ _ _
                                                            (Classical.byContradiction q161) q97 (Tropic.Op.maxComp q6 (x - y) q8 q156) :); have q164 := (Tropic.Lin.ofGood _ _ false q7 true _ _ (Tropic.spot_intro q6 q16 12 q13 29 rfl rfl)
                                                            (Classical.byContradiction q163) :); have q174 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) q164 _ q173 :); have q176 := (fun
                                                            (q150 : ¬Tropic.Cmp q6 q43 q7 q12) => have q153 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q16 13 q12 29 rfl rfl) q150 :);
                                                            have q154 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 7)) (@Tropic.Lin.ofGood q6 q16 _ q7 _ _ _ q17 (Classical.byContradiction q92)) (Tropic.Pack.spot
                                                            (Nat.pow 29 13)) q153 :); have q155 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q152) _ q154 :); (Tropic.Lin.finish q6 q16 false q7 false (Tropic.Pack.spot
                                                            (Nat.pow 29 2)) (Tropic.spot_intro q6 q16 2 q7 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))))) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))) (Tropic.Pack.swap
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))))))))
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.plus
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))) (Tropic.Pack.spot (Nat.pow 29 0))))) (Tropic.Lin.plus _ _ _ _ _ q155 _ q174) 0
                                                            (@Tropic.checked q6 q16 _ 29 rfl rfl) q90 :) :); have q177 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 2 q7 29 rfl rfl) _ _
                                                            (Tropic.spot_intro q6 q16 13 q12 29 rfl rfl) (Classical.byContradiction q176) q90 (Tropic.Mag.twoMark q6 (v G)) :); have q178 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                            (Tropic.spot_intro q6 q16 13 q12 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q11 29 rfl rfl) q148 q97 _ (Tropic.Mag.plus _ _ _ _ q149 _ q177)
                                                            (@Tropic.checked q6 q16 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q178 :) :); have q180 := (Tropic.Step.of_zero q6 q12 true (Classical.byContradiction q179) :); have q181 := (fun
                                                            (q96 : Tropic.Promo q6 true q9 q12) => Tropic.Step.promo_sign _ _ _ _ q96 q180 :); have q182 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                            (Tropic.spot_intro q6 q16 13 q12 29 rfl rfl) q181 :); have q184 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) q182 (Tropic.Pack.spot
                                                            (Nat.pow 29 12)) q183 :); have q188 := (fun (q186 : Tropic.Good q6 false false q9) => Tropic.Lin.finish q6 q16 false q7 false (Tropic.Pack.spot (Nat.pow 29 2))
                                                            (Tropic.spot_intro q6 q16 2 q7 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot
                                                            (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3))))
                                                            (@Tropic.Lin.plus q6 q16 _ q7 _ (@Tropic.Lin.ofZero q6 q16 _ q7 _ (Tropic.Lin.rzNeg _ _ _ q19)) _ (@Tropic.Lin.plus q6 q16 _ q7 _ q30 _ (@Tropic.Lin.ofGood q6 q16 _ q7 _ q9 _
                                                            (Tropic.spot_intro q6 q16 3 q9 29 rfl rfl) q186))) 0 (@Tropic.checked q6 q16 _ 29 rfl rfl) q90 :); have q197 := (fun (q191 : ¬Tropic.Cmp q6 q43 q7 q9) =>
                                                            have q192 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q16 3 q9 29 rfl rfl) q191 :); have q193 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                            (Nat.pow 29 8)) q30 (Tropic.Pack.spot (Nat.pow 29 3)) q192 :); have q194 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q16 _ q7 _ (Tropic.Lin.rzNeg _ _ _ q19)) _ q193 :);
                                                            (Tropic.Lin.finish q6 q16 false q7 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q6 q16 2 q7 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) q194 0 q195 q90 :) :); have q198 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 2 q7 29 rfl rfl) _ _
                                                            (Tropic.spot_intro q6 q16 3 q9 29 rfl rfl) (Classical.byContradiction q197) q90 (Tropic.Mag.twoMark q6 (v G)) :); have q201 := (fun (q185 : Tropic.Promo q6 false q9 q14) =>
                                                            have q189 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q185) q188 :); have q190 := (Tropic.Mag.weak _ _ _ q43 _ _
                                                            (Tropic.spot_intro q6 q16 3 q9 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 14 q14 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q185) q188 (Tropic.Mag.twoMark q6 (v G)) :);
                                                            have q199 := (Tropic.Mag.plus _ _ _ _ q149 _ (Tropic.Mag.plus _ _ _ _ q190 _ q198) :); have q200 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                            (Tropic.spot_intro q6 q16 14 q14 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q11 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx G x) hx)) q189 _ q199
                                                            (@Tropic.checked q6 q16 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q200 :) :); have q202 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q16 14 q14 29 rfl rfl) q201 :);
                                                            have q212 := (fun (q206 : Tropic.Good q6 true true q9) => have q207 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q6 (q2 - q3) q8) q206 :);
                                                            have q208 := (Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q6 q16 3 q9 29 rfl rfl) q207 :); have q209 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                            (Nat.pow 29 8)) q30 (Tropic.Pack.spot (Nat.pow 29 3)) q208 :); have q210 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q16 _ q7 _ (Tropic.Lin.rzNeg _ _ _ q19)) _ q209 :);
                                                            (Tropic.Lin.finish q6 q16 false q7 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q6 q16 2 q7 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) q210 0 q195 q90 :) :); have q214 := (fun (q4 : ¬Tropic.Promo q6 true q9 q10) => have q203 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                            (Tropic.spot_intro q6 q16 0 q10 29 rfl rfl) q4 :); have q204 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 14)) q202 (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 29 0))) q203 :); have q205 := (Tropic.Lin.plus _ _ _ _ _ q95 _ (Tropic.Lin.plus _ _ _ _ _ q184 _ q204) :); (Tropic.Lin.finish q6 q16 true q9 true (Tropic.Pack.spot
                                                            (Nat.pow 29 3)) (@Tropic.spot_intro q6 _ 3 q9 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))) (Tropic.Pack.swap
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))))) (Tropic.Pack.plus
                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))))
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))))))) (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))
                                                            (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))))) q205 0
                                                            (@Tropic.checked q6 q16 _ 29 rfl rfl) q212 :) :); have q215 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q214) :); have q216 := (Tropic.Mag.plus _ _ _ _ q149 _
                                                            (@Tropic.Mag.plus q6 q16 _ _ (@Tropic.Mag.weak q6 q16 _ q43 q9 _ (Tropic.spot_intro q6 q16 3 q9 29 rfl rfl) q10 _ (Tropic.spot_intro q6 q16 0 q10 29 rfl rfl) q215 q188
                                                            (Tropic.Mag.twoMark q6 (v G))) _ q198) :); have q218 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q10 29 rfl rfl) _ _
                                                            (Tropic.spot_intro q6 q16 1 q11 29 rfl rfl) q51 (Tropic.Step.cmp_link _ q43 _ _ q215 q188) _ q216 q217 :); (Tropic.Mag.finish _ _ q218 :)
                                                          exact Classical.byContradiction q219)

theorem res_eq {z : G.R} (h : x =ₐ[G.v] z.val) : G.res x = z := by
  rw [R.eq_iff]; (set_option backward.isDefEq.respectTransparency false in
                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                  let q5 := Tropic.Step.one q4
                  let q7 := Tropic.Step.two q4
                  let q8 := R.val (res G x) - R.val z
                  let q9 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => x - R.val (res G x)) (Tropic.fork q4 1 (fun h => q5) fun h => q8)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => x) fun h =>
                    R.val z) (Tropic.fork q4 5 (fun h => x - R.val z) fun h => R.val (res G x))) }
                  have q10 := Tropic.spot_intro q4 q9 5 (x - R.val z) 13 rfl rfl
                  have q11 := Tropic.Lin.radd _ _ _ _ q10 _ _ (Tropic.spot_intro q4 q9 4 (R.val z) 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 3 x 13 rfl rfl) (Tropic.Op.subRow q4 x (R.val z))
                  have q12 := Tropic.Lin.ofZero _ _ false x _ (Tropic.Lin.rzNeg _ _ _ q11)
                  have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (v G) q5 (x - R.val z)) (@Iff.refl _) h
                  have q27 := Tropic.checked q4 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))) 13 rfl rfl
                  have q29 := fun (q2 : ¬Tropic.Cmp q4 (v G) x q5) => have q19 := (fun (q13 : Tropic.Cmp q4 q7 x (R.val z)) => have q15 := (Tropic.Step.cmp_link _ _ _ _ q13 (Tropic.Step.cmp_z _ _ _ _ q2) :);
                    have q16 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q9 4 (R.val z) 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 1 q5 13 rfl rfl) (@R.mod G z) q15 (Tropic.Mag.rootMark q4 (v G)) :);
                    have q17 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q9 3 x 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 4 (R.val z) 13 rfl rfl) q13 (Tropic.Step.cmp_z _ _ _ _ q2) (Tropic.Mag.twoMark q4 (v G)) :);
                    have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q9 1 q5 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 3 x 13 rfl rfl) q2 (Tropic.Step.cmp_z _ _ _ _ q14) _ (Tropic.Mag.plus _ _ _ _ q16 _ q17)
                    (@Tropic.checked q4 q9 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q18 :) :); have q20 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q9 4 (R.val z) 13 rfl rfl) q19 :); have q23 := (fun
                    (q6 : ¬Tropic.Cmp q4 q7 x (x - R.val z)) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 4)) q20 (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q6) :);
                    (Tropic.Lin.finish q4 q9 false x false (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro q4 _ 3 x 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                    (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q21) 0
                    (@Tropic.checked q4 q9 _ 13 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q2) :) :); have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q2) :); have q25 := (Tropic.Mag.strong _ _
                    (v G) _ _ _ (Tropic.spot_intro q4 q9 1 q5 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 3 x 13 rfl rfl) q2 (Tropic.Step.cmp_z _ _ _ _ q14) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _
                    (Tropic.spot_intro q4 q9 3 x 13 rfl rfl) _ _ q10 (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q2) (Tropic.Mag.twoMark q4 (v G)) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _
                    (Tropic.spot_intro q4 q9 1 q5 13 rfl rfl) q14 q24 _ (Tropic.Mag.plus _ _ _ _ q25 _ q26) q27 :); (Tropic.Mag.finish _ _ q28 :)
                  have q30 := Tropic.Op.impApp _ _ (@res_approx G x) (Classical.byContradiction q29)
                  have q31 := @Iff.mp _ (¬Tropic.Cmp q4 (v G) q5 (x - R.val (res G x))) (@Iff.refl _) q30
                  have q33 := Tropic.Lin.rzPlus _ _ _ q11 _ (@Tropic.Lin.rzNeg q4 q9 _ (@Tropic.Lin.radd q4 q9 _ _ (@Tropic.spot_intro q4 q9 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q4 q9 6 _ 13 rfl rfl) x _
                    (Tropic.spot_intro q4 q9 3 x 13 rfl rfl) (@Tropic.Op.subRow q4 x _)))
                  have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q9 _ (@Tropic.Lin.radd q4 q9 q8 _ (Tropic.spot_intro q4 q9 2 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 4 (R.val z) 13 rfl rfl) _ _
                    (@Tropic.spot_intro q4 q9 6 _ 13 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ q33
                  have q41 := Tropic.spot_intro q4 q9 0 (x - R.val (res G x)) 13 rfl rfl
                  have q48 := fun (q1 : ¬AlmostEq (v G) (R.val (res G x)) (R.val z)) => have q37 := (fun (q36 : ¬Tropic.Cmp q4 (v G) q5 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q36) :); have q38 := (Tropic.Step.cmp_link _ _ _ _
                    (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q14) :); have q40 := (fun (q35 : Tropic.Cmp q4 q7 q8 (x - R.val z)) => have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _
                    (Tropic.spot_intro q4 q9 1 q5 13 rfl rfl) q14 (Tropic.Step.cmp_link _ _ _ _ q35 q38) _ (@Tropic.Mag.plus q4 q9 _ _ (@Tropic.Mag.weak q4 q9 _ _ q5 _ (Tropic.spot_intro q4 q9 1 q5 13 rfl rfl) q8 _
                    (Tropic.spot_intro q4 q9 2 q8 13 rfl rfl) (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.rootMark q4 (v G))) _ (@Tropic.Mag.weak q4 q9 _ q7 q8 _
                    (Tropic.spot_intro q4 q9 2 q8 13 rfl rfl) _ _ q10 q35 q38 (Tropic.Mag.twoMark q4 (v G)))) (@Tropic.checked q4 q9 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q39 :) :); have q45 := (fun (q32 : ¬Tropic.Cmp q4 q7 q8 (x - R.val
                    (res G x))) => have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q10 q40) (Tropic.Pack.spot (Nat.pow 13 0))
                    (Tropic.Lin.ofSmall _ _ false _ false _ _ q41 q32) :); have q43 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q34) _ q42 :); (Tropic.Lin.finish q4 q9 false q8 true (Tropic.Pack.spot (Nat.pow 13 2))
                    (Tropic.spot_intro q4 q9 2 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 13 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))
                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) (Tropic.Pack.plus (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0)))) q43 0 (@Tropic.checked q4 q9 _ 13 rfl rfl) q38 :) :); have q46 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q38 :);
                    have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q31 q46 _ (@Tropic.Mag.plus q4 q9 _ _ (@Tropic.Mag.weak q4 q9 _ _ q5 _
                    (Tropic.spot_intro q4 q9 1 q5 13 rfl rfl) q8 _ (Tropic.spot_intro q4 q9 2 q8 13 rfl rfl) (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.rootMark q4 (v G))) _ (@Tropic.Mag.weak q4 q9 _ q7 q8 _
                    (Tropic.spot_intro q4 q9 2 q8 13 rfl rfl) _ _ q41 (Classical.byContradiction q45) q38 (Tropic.Mag.twoMark q4 (v G)))) (@Tropic.checked q4 q9 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q47 :)
                  exact Classical.byContradiction q48)

theorem res_of_not_mod (h : ¬ G.Mod x) : G.res x = 0 := dif_neg h

theorem res_neg (x : ℝˢ) : G.res (-x) = -G.res x := by
  by_cases h : G.Mod x
  · apply res_eq; rw [R.val_neg]; (set_option backward.isDefEq.respectTransparency false in
                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                   let q5 := -x - -R.val (res G x)
                                   let q6 := x - R.val (res G x)
                                   let q7 := Tropic.Step.one q4
                                   let q8 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q7) (Tropic.fork q4 2 (fun h => q5) fun h => -x)) (Tropic.fork q4 5
                                     (Tropic.fork q4 4 (fun h => x) fun h => Tropic.Step.zero q4) (Tropic.fork q4 6 (fun h => -R.val (res G x)) fun h => R.val (res G x))) }
                                   have q9 := Tropic.spot_intro q4 q8 5 (Tropic.Step.zero q4) 15 rfl rfl
                                   have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 3 (-x) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q8 4 x 15 rfl rfl) _ _ q9 (Tropic.Op.negRow q4 x)
                                   have q11 := Tropic.spot_intro q4 q8 6 (-R.val (res G x)) 15 rfl rfl
                                   have q12 := Tropic.spot_intro q4 q8 7 (R.val (res G x)) 15 rfl rfl
                                   have q13 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q9 (Tropic.Op.negRow q4 (R.val (res G x)))
                                   have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ q13
                                   have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 q5 _ (@Tropic.spot_intro q4 q8 2 q5 15 rfl rfl) _ _ q11 _ _ (Tropic.spot_intro q4 q8 3 (-x) 15 rfl rfl)
                                     (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 q6 _ (@Tropic.spot_intro q4 q8 0 q6 15 rfl rfl) _ _ q12 x _ (Tropic.spot_intro q4 q8 4 x 15 rfl rfl)
                                     (@Tropic.Op.subRow q4 x _)))
                                   have q16 := Tropic.Lin.ofZero _ _ false q5 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
                                   have q21 := @Iff.mp _ (¬Tropic.Cmp q4 (v G) q7 q6) (@Iff.refl _) (Tropic.Op.impApp _ _ (@res_approx G x) h)
                                   have q28 := Tropic.checked q4 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 15 2)))))) 15 rfl rfl
                                   have q30 := fun (q1 : ¬AlmostEq (v G) (-x) (-R.val (res G x))) => have q20 := (fun (q19 : ¬Tropic.Cmp q4 (v G) q7 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :); have q22 := (Tropic.Step.cmp_link _ _ _ _
                                     (Classical.byContradiction q20) (Tropic.Step.cmp_z _ _ _ _ q21) :); have q24 := (fun (q2 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q5 q6) => have q17 := (Tropic.Lin.ofSmall q4 q8 false q5 false q6
                                     (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q4 q8 0 q6 15 rfl rfl) q2 :); have q18 := (Tropic.Lin.plus q4 q8 false q5 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                                     (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))) q16 (Tropic.Pack.spot (Nat.pow 15 0)) q17 :); (Tropic.Lin.finish q4 q8 false q5 true (Tropic.Pack.spot
                                     (Nat.pow 15 2)) (@Tropic.spot_intro q4 _ 2 q5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                     (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7)))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 6)))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 15 4))))))) (Tropic.Pack.spot (Nat.pow 15 0))) q18 0 (@Tropic.checked q4 q8 _ 15 rfl rfl) q22 :) :); have q25 := (Tropic.Step.cmp_link _ _ _ _
                                     (Classical.byContradiction q24) q22 :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q8 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q4 q8 2 q5 15 rfl rfl) (Classical.byContradiction q20)
                                     (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Mag.rootMark q4 (v G)) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q8 2 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q8 0 q6 15 rfl rfl)
                                     (Classical.byContradiction q24) q22 (Tropic.Mag.twoMark q4 (v G)) :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q8 0 q6 15 rfl rfl) _ _
                                     (Tropic.spot_intro q4 q8 1 q7 15 rfl rfl) q21 q25 _ (Tropic.Mag.plus _ _ _ _ q26 _ q27) q28 :); (Tropic.Mag.finish _ _ q29 :)
                                   exact Classical.byContradiction q30)
  · rw [res_of_not_mod h, res_of_not_mod (by (set_option backward.isDefEq.respectTransparency false in
                                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                              let q5 := Tropic.Step.one q4
                                              have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                              have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => x) (Tropic.fork q4 2 (fun h => -x) fun h => Tropic.Step.zero q4) }) 2
                                                (-x) 7 rfl rfl
                                              have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => x) (Tropic.fork q4 2 (fun h => -x) fun h => Tropic.Step.zero q4) }) 1 x 7 rfl rfl
                                              have q13 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => x) (Tropic.fork q4 2 (fun h => -x) fun h => Tropic.Step.zero q4) }) 3
                                                (Tropic.Step.zero q4) 7 rfl rfl
                                              have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (Tropic.Op.negRow q4 x)
                                              have q15 := Tropic.Lin.ofZero _ _ false x _ (Tropic.Lin.rzNeg _ _ _ q14)
                                              have q17 := @Iff.mp _ (¬Tropic.Cmp q4 (v G) x q5) (Iff.refl (¬Mod G x)) h
                                              have q19 := fun (q10 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) x (-x)) => have q16 := (Tropic.Lin.plus q4
                                                ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => x) (Tropic.fork q4 2 (fun h => -x) fun h => Tropic.Step.zero q4) }) false x (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ false x true _ _ q13 rfl) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q10) :);
                                                (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q4 _ 1 x 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q15 _ q16) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q17) :)
                                              have q20 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q17)
                                              have q21 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => x) (Tropic.fork q4 2 (fun h => -x) fun h => Tropic.Step.zero q4) }) 0 q5 7 rfl rfl
                                              have q24 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => x) (Tropic.fork q4 2 (fun h => -x) fun h => Tropic.Step.zero q4) }) (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                              have q26 := fun (q1 : ¬¬Mod G (-x)) => have q9 := (fun (q8 : ¬Tropic.Cmp q4 (v G) (-x) q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q8) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q21
                                                (Classical.byContradiction q9) q20 (Tropic.Mag.rootMark q4 (v G)) :); have q23 := (Tropic.Mag.plus _ _ _ _ q22 _ (@Tropic.Mag.weak q4 _ _ _ x _ q12 _ _ q11 (Classical.byContradiction q19)
                                                (Tropic.Step.cmp_z _ _ _ _ q17) (@Tropic.Mag.twoMark q4 _)) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q12 q17 q7 _ q23 q24 :); (Tropic.Mag.finish _ _ q25 :)
                                              exact Classical.byContradiction q26)),neg_zero]


theorem res_add (hx : G.Mod x) (hy : G.Mod y) :
    G.res (x+y) = (G.res x)+(G.res y) := by
  apply res_eq; rw [R.val_add]; (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := R.val (res G x) + R.val (res G y)
                                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                 let q6 := Tropic.Step.two q5
                                 let q7 := x + y - q2
                                 let q8 := y - R.val (res G y)
                                 let q9 := Tropic.Step.one q5
                                 let q10 := x - R.val (res G x)
                                 let q11 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q9) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h => x) fun h =>
                                                                    y))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => x + y) fun h => R.val (res G x)) (Tropic.fork q5 7 (fun h => R.val (res G y)) (Tropic.fork q5 8 (fun h => q2) fun h =>
                                   q10))) }
                                 have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 3 x 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 y 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 5 (x + y) 19 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ))
                                   (x + y))
                                 have q13 := Tropic.spot_intro q5 q11 6 (R.val (res G x)) 19 rfl rfl
                                 have q14 := Tropic.spot_intro q5 q11 7 (R.val (res G y)) 19 rfl rfl
                                 have q15 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ (Tropic.spot_intro q5 q11 8 q2 19 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q2)
                                 have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q15
                                 have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 2 q7 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 8 q2 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 5 (x + y) 19 rfl rfl) (Tropic.Op.subRow q5
                                   (x + y) q2)
                                 have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q10 _ (@Tropic.spot_intro q5 q11 9 q10 19 rfl rfl) _ _ q13 x _ (Tropic.spot_intro q5 q11 3 x 19 rfl rfl)
                                   (@Tropic.Op.subRow q5 x _))) _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q8 _ (@Tropic.spot_intro q5 q11 0 q8 19 rfl rfl) _ _ q14 y _ (Tropic.spot_intro q5 q11 4 y 19 rfl rfl)
                                   (@Tropic.Op.subRow q5 y _)))
                                 have q19 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
                                 have q23 := @Iff.mp _ (¬Tropic.Cmp q5 (v G) q9 q8) (@Iff.refl _) (Tropic.Op.impApp _ _ (@res_approx G y) hy)
                                 have q25 := @Iff.mp _ (¬Tropic.Cmp q5 (v G) q9 q10) (@Iff.refl _) (Tropic.Op.impApp _ _ (@res_approx G x) hx)
                                 have q28 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 19 2)))))) 19 rfl rfl
                                 have q39 := fun (q1 : ¬AlmostEq (v G) (x + y) q2) => have q22 := (fun (q21 : ¬Tropic.Cmp q5 (v G) q9 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :); have q24 := (Tropic.Step.cmp_link _ _ _ _
                                   (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q9 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q7 19 rfl rfl)
                                   (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.rootMark q5 (v G)) :); have q30 := (fun (q20 : Tropic.Cmp q5 q6 q7 q10) => have q27 := (Tropic.Mag.weak _ _ _ _ _ _
                                   (Tropic.spot_intro q5 q11 2 q7 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 9 q10 19 rfl rfl) q20 q24 (Tropic.Mag.twoMark q5 (v G)) :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                   (Tropic.spot_intro q5 q11 9 q10 19 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q9 19 rfl rfl) q25 (Tropic.Step.cmp_link _ _ _ _ q20 q24) _ (Tropic.Mag.plus _ _ _ _ q26 _ q27) q28 :);
                                   (Tropic.Mag.finish _ _ q29 :) :); have q31 := (Tropic.Lin.ofSmall q5 q11 false q7 false q10 (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q5 q11 9 q10 19 rfl rfl) q30 :); have q36 := (fun
                                   (q3 : ¬Tropic.Cmp q5 q6 q7 q8) => have q32 := (Tropic.Lin.ofSmall q5 q11 false q7 false q8 (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q5 q11 0 q8 19 rfl rfl) q3 :);
                                   have q33 := (Tropic.Lin.plus q5 q11 false q7 (Tropic.Pack.spot (Nat.pow 19 9)) q31 (Tropic.Pack.spot (Nat.pow 19 0)) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _
                                   (Tropic.Lin.ofZero _ _ false q7 _ q19) _ q33 :); (Tropic.Lin.finish q5 q11 false q7 false (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q5 _ 2 q7 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot
                                   (Nat.pow 19 0)))) q34 0 (@Tropic.checked q5 q11 _ 19 rfl rfl) q24 :) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q24 :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                   (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx G y) hy)) q37 _ (@Tropic.Mag.plus q5 q11 _ _ q26 _
                                   (@Tropic.Mag.weak q5 q11 _ q6 q7 _ (Tropic.spot_intro q5 q11 2 q7 19 rfl rfl) q8 _ (Tropic.spot_intro q5 q11 0 q8 19 rfl rfl) (Classical.byContradiction q36) q24 (Tropic.Mag.twoMark q5 (v G))))
                                   (@Tropic.checked q5 q11 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q38 :)
                                 exact Classical.byContradiction q39)

theorem res_sub (hx : G.Mod x) (hy : G.Mod y) :
    G.res (x-y) = (G.res x)-(G.res y) := by
  apply res_eq; rw [R.val_sub]; (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := R.val (res G x)
                                 let q3 := R.val (res G y)
                                 let q4 := q2 - q3
                                 have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                 let q8 := Tropic.Step.two q7
                                 let q9 := x - y - q4
                                 let q10 := y - q3
                                 let q11 := Tropic.Step.one q7
                                 let q12 := x - q2
                                 let q13 : (Tropic.Basis q7) := { base := 19, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q11) (Tropic.fork q7 2 (fun h => q9) (Tropic.fork q7 3 (fun h => x - y)
                                                                    fun h => y))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => x) fun h => q4) (Tropic.fork q7 7 (fun h => q3) (Tropic.fork q7 8 (fun h => q2) fun h => q12))) }
                                 have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 3 (x - y) 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 4 y 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 5 x 19 rfl rfl) (Tropic.Op.subRow q7 x y)
                                 have q15 := Tropic.Lin.radd q7 q13 q4 (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.spot_intro q7 q13 6 q4 19 rfl rfl) q3 (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q7 q13 7 q3 19 rfl rfl) q2
                                   (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.spot_intro q7 q13 8 q2 19 rfl rfl) (Tropic.Op.subRow q7 q2 q3)
                                 have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
                                 have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 9 q12 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 8 q2 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 5 x 19 rfl rfl) (Tropic.Op.subRow q7 x q2)
                                 have q18 := Tropic.Lin.rzPlus _ _ _ q17 _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 q10 _ (@Tropic.spot_intro q7 q13 0 q10 19 rfl rfl) q3 _ (Tropic.spot_intro q7 q13 7 q3 19 rfl rfl) y _
                                   (Tropic.spot_intro q7 q13 4 y 19 rfl rfl) (@Tropic.Op.subRow q7 y q3)))
                                 have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 q9 _ (@Tropic.spot_intro q7 q13 2 q9 19 rfl rfl) q4 _ (Tropic.spot_intro q7 q13 6 q4 19 rfl rfl) _ _
                                   (Tropic.spot_intro q7 q13 3 (x - y) 19 rfl rfl) (@Tropic.Op.subRow q7 _ q4))) _ q18
                                 have q20 := Tropic.Lin.ofZero _ _ false q9 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q19)
                                 have q24 := @Iff.mp _ (¬Tropic.Cmp q7 (v G) q11 q10) (@Iff.refl _) (Tropic.Op.impApp _ _ (@res_approx G y) hy)
                                 have q26 := @Iff.mp _ (¬Tropic.Cmp q7 (v G) q11 q12) (@Iff.refl _) (Tropic.Op.impApp _ _ (@res_approx G x) hx)
                                 have q29 := Tropic.checked q7 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 19 2)))))) 19 rfl rfl
                                 have q39 := fun (q1 : ¬AlmostEq (v G) (x - y) q4) => have q23 := (fun (q22 : ¬Tropic.Cmp q7 (v G) q11 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q22) :); have q25 := (Tropic.Step.cmp_link _ _ _ _
                                   (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q24) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q13 1 q11 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 2 q9 19 rfl rfl)
                                   (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.rootMark q7 (v G)) :); have q31 := (fun (q21 : Tropic.Cmp q7 q8 q9 q12) => have q28 := (Tropic.Mag.weak _ _ _ _ _ _
                                   (Tropic.spot_intro q7 q13 2 q9 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 9 q12 19 rfl rfl) q21 q25 (Tropic.Mag.twoMark q7 (v G)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                   (Tropic.spot_intro q7 q13 9 q12 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q11 19 rfl rfl) q26 (Tropic.Step.cmp_link _ _ _ _ q21 q25) _ (Tropic.Mag.plus _ _ _ _ q27 _ q28) q29 :);
                                   (Tropic.Mag.finish _ _ q30 :) :); have q32 := (Tropic.Lin.ofSmall q7 q13 false q9 true q12 (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q7 q13 9 q12 19 rfl rfl) q31 :); have q36 := (fun
                                   (q5 : ¬Tropic.Cmp q7 q8 q9 q10) => have q33 := (Tropic.Lin.ofSmall q7 q13 false q9 false q10 (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q7 q13 0 q10 19 rfl rfl) q5 :);
                                   have q34 := (Tropic.Lin.plus q7 q13 false q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q32 (Tropic.Pack.spot (Nat.pow 19 0)) q33 :); (Tropic.Lin.finish q7 q13 false q9 true (Tropic.Pack.spot
                                   (Nat.pow 19 2)) (@Tropic.spot_intro q7 _ 2 q9 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
                                   (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 6)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 19 4)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q34) 0
                                   (@Tropic.checked q7 q13 _ 19 rfl rfl) q25 :) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q25 :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                   (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx G y) hy)) q37 _ (@Tropic.Mag.plus q7 q13 _ _ q27 _
                                   (@Tropic.Mag.weak q7 q13 _ q8 q9 _ (Tropic.spot_intro q7 q13 2 q9 19 rfl rfl) q10 _ (Tropic.spot_intro q7 q13 0 q10 19 rfl rfl) (Classical.byContradiction q36) q25 (Tropic.Mag.twoMark q7 (v G))))
                                   (@Tropic.checked q7 q13 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q38 :)
                                 exact Classical.byContradiction q39)

set_option maxHeartbeats 4000000 in
theorem res_max (hx : G.Mod x) (hy : G.Mod y) :
    G.res (max x y) = max (G.res x) (G.res y) := by
  apply res_eq; rw [R.val_max]; (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := R.val (res G x)
                                 let q3 := R.val (res G y)
                                 let q4 := max q2 q3
                                 have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                 let q8 := Tropic.Step.two q7
                                 let q9 := max x y - q4
                                 let q10 := x - q2
                                 let q13 := y - q3
                                 have q14 := @Iff.mp _ (¬Tropic.Cmp q7 (v G) (Tropic.Step.one q7) q13) (@Iff.refl _) (Tropic.Op.impApp _ _ (@res_approx G y) hy)
                                 let q16 := Tropic.Op.sub q7 q4 q3
                                 let q17 := Tropic.Op.sub q7 (max x y) x
                                 let q18 := Tropic.Op.sub q7 (max x y) y
                                 let q19 := Tropic.Op.sub q7 q4 q2
                                 let q20 : (Tropic.Basis q7) := { base := 25, env := Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q10) (Tropic.fork q7 1 (fun h => q9) fun h => q16)) (Tropic.fork q7 4 (Tropic.fork q7 3
                                                                    (fun h => Tropic.Step.one q7) fun h => q17) (Tropic.fork q7 5 (fun h => x) fun h => max x y))) (Tropic.fork q7 9 (Tropic.fork q7 7 (fun h => q18) (Tropic.fork q7 8
                                   (fun h => y) fun h => q19)) (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => q2) fun h => q4) (Tropic.fork q7 12 (fun h => q3) fun h => q13))) }
                                 have q21 := Tropic.spot_intro q7 q20 3 (Tropic.Step.one q7) 25 rfl rfl
                                 have q22 := @Iff.mp _ (¬Tropic.Cmp q7 (v G) (Tropic.Step.one q7) q10) (@Iff.refl _) (Tropic.Op.impApp _ _ (@res_approx G x) hx)
                                 have q25 := Tropic.checked q7 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 25 1)))))) 25 rfl rfl
                                 have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 q17 _ (@Tropic.spot_intro q7 q20 4 q17 25 rfl rfl) x _ (@Tropic.spot_intro q7 q20 5 x 25 rfl rfl) _ _
                                   (@Tropic.spot_intro q7 q20 6 _ 25 rfl rfl) (@Tropic.Op.subRow q7 _ x))) _ (@Tropic.Lin.rzPlus q7 q20 _ (@Tropic.Lin.radd q7 q20 q18 _ (@Tropic.spot_intro q7 q20 7 q18 25 rfl rfl) y _
                                   (@Tropic.spot_intro q7 q20 8 y 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 6 _ 25 rfl rfl) (@Tropic.Op.subRow q7 _ y)) _ (@Tropic.Lin.radd q7 q20 q19 _ (@Tropic.spot_intro q7 q20 9 q19 25 rfl rfl) q2 _
                                   (@Tropic.spot_intro q7 q20 10 q2 25 rfl rfl) q4 _ (@Tropic.spot_intro q7 q20 11 q4 25 rfl rfl) (@Tropic.Op.subRow q7 q4 q2)))
                                 have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q20 13 q13 25 rfl rfl) _ _ (Tropic.spot_intro q7 q20 12 q3 25 rfl rfl) _ _ (Tropic.spot_intro q7 q20 8 y 25 rfl rfl) (Tropic.Op.subRow q7 y q3)
                                 have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 q10 _ (Tropic.spot_intro q7 q20 0 q10 25 rfl rfl) q2 _ (@Tropic.spot_intro q7 q20 10 q2 25 rfl rfl) x _
                                   (@Tropic.spot_intro q7 q20 5 x 25 rfl rfl) (@Tropic.Op.subRow q7 x q2))) _ q30
                                 have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 q16 _ (Tropic.spot_intro q7 q20 2 q16 25 rfl rfl) q3 _ (@Tropic.spot_intro q7 q20 12 q3 25 rfl rfl) q4 _
                                   (@Tropic.spot_intro q7 q20 11 q4 25 rfl rfl) (@Tropic.Op.subRow q7 q4 q3))) _ q31
                                 have q33 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q32)
                                 have q34 := Tropic.Lin.ofGood _ _ true q16 false _ _ (Tropic.spot_intro q7 q20 4 q17 25 rfl rfl) (Tropic.Op.maxX q7 x y)
                                 have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q20 9 q19 25 rfl rfl) _ _ (Tropic.spot_intro q7 q20 10 q2 25 rfl rfl) _ _ (Tropic.spot_intro q7 q20 11 q4 25 rfl rfl) (Tropic.Op.subRow q7 q4 q2)
                                 have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 q17 _ (Tropic.spot_intro q7 q20 4 q17 25 rfl rfl) x _ (@Tropic.spot_intro q7 q20 5 x 25 rfl rfl) _ _
                                   (@Tropic.spot_intro q7 q20 6 _ 25 rfl rfl) (@Tropic.Op.subRow q7 _ x))) _ q36
                                 have q38 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl) _ _ (Tropic.spot_intro q7 q20 11 q4 25 rfl rfl) _ _ (Tropic.spot_intro q7 q20 6 (max x y) 25 rfl rfl) (Tropic.Op.subRow q7
                                   (max x y) q4)
                                 have q39 := Tropic.Lin.rzPlus _ _ _ q38 _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 q10 _ (Tropic.spot_intro q7 q20 0 q10 25 rfl rfl) q2 _ (Tropic.spot_intro q7 q20 10 q2 25 rfl rfl) x _
                                   (@Tropic.spot_intro q7 q20 5 x 25 rfl rfl) (@Tropic.Op.subRow q7 x q2)))
                                 have q40 := Tropic.Lin.ofZero _ _ false q9 _ (Tropic.Lin.rzPlus _ _ _ q37 _ q39)
                                 have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q20 2 q16 25 rfl rfl) _ _ (Tropic.spot_intro q7 q20 12 q3 25 rfl rfl) _ _ (Tropic.spot_intro q7 q20 11 q4 25 rfl rfl) (Tropic.Op.subRow q7 q4 q3)
                                 have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 q18 _ (Tropic.spot_intro q7 q20 7 q18 25 rfl rfl) y _ (Tropic.spot_intro q7 q20 8 y 25 rfl rfl) _ _
                                   (Tropic.spot_intro q7 q20 6 (max x y) 25 rfl rfl) (@Tropic.Op.subRow q7 _ y))) _ q45
                                 have q47 := Tropic.Lin.rzPlus _ _ _ q46 _ (@Tropic.Lin.rzPlus q7 q20 _ q38 _ (@Tropic.Lin.rzNeg q7 q20 _ q30))
                                 have q53 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q20 4 q17 25 rfl rfl) _ _ (Tropic.spot_intro q7 q20 5 x 25 rfl rfl) _ _ (Tropic.spot_intro q7 q20 6 (max x y) 25 rfl rfl) (Tropic.Op.subRow q7
                                   (max x y) x)
                                 have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 q18 _ (Tropic.spot_intro q7 q20 7 q18 25 rfl rfl) y _ (Tropic.spot_intro q7 q20 8 y 25 rfl rfl) _ _
                                   (Tropic.spot_intro q7 q20 6 (max x y) 25 rfl rfl) (@Tropic.Op.subRow q7 _ y))) _ (@Tropic.Lin.rzNeg q7 q20 _ q36)
                                 have q55 := Tropic.Lin.rzPlus _ _ _ q45 _ (@Tropic.Lin.rzPlus q7 q20 _ (@Tropic.Lin.radd q7 q20 q10 _ (Tropic.spot_intro q7 q20 0 q10 25 rfl rfl) q2 _ (Tropic.spot_intro q7 q20 10 q2 25 rfl rfl) x _
                                   (Tropic.spot_intro q7 q20 5 x 25 rfl rfl) (@Tropic.Op.subRow q7 x q2)) _ (@Tropic.Lin.rzNeg q7 q20 _ q30))
                                 have q56 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q53 _ q54) _ q55
                                 have q62 := Tropic.Lin.ofGood _ _ true q18 false _ _ (Tropic.spot_intro q7 q20 9 q19 25 rfl rfl) (Tropic.Op.maxX q7 q2 q3)
                                 have q72 := Tropic.checked q7 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot
                                   (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.spot (Nat.pow 25 11)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 25 5))))))) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.swap
                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 1)) 1))) 25 rfl rfl
                                 have q131 := fun (q1 : ¬AlmostEq (v G) (max x y) q4) => have q12 := (fun (q11 : ¬Tropic.Cmp q7 (v G) (Tropic.Step.one q7) q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :);
                                   have q15 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q12) (Tropic.Step.cmp_z _ _ _ _ q14) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl)
                                   (Classical.byContradiction q12) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.rootMark q7 (v G)) :); have q27 := (fun (q5 : Tropic.Cmp q7 q8 q9 q10) => have q24 := (Tropic.Mag.weak _ _ _ _ _ _
                                   (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl) _ _ (Tropic.spot_intro q7 q20 0 q10 25 rfl rfl) q5 q15 (Tropic.Mag.twoMark q7 (v G)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                   (Tropic.spot_intro q7 q20 0 q10 25 rfl rfl) _ _ q21 q22 (Tropic.Step.cmp_link _ _ _ _ q5 q15) _ (Tropic.Mag.plus _ _ _ _ q23 _ q24) q25 :); (Tropic.Mag.finish _ _ q26 :) :); have q51 := (fun
                                   (q49 : Tropic.Cmp q7 q8 q9 q13) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q7 q20 _ _ q13 _ (Tropic.spot_intro q7 q20 13 q13 25 rfl rfl) _ _ q21 q14 (@Tropic.Step.cmp_link q7 q8 q9 q13 q49 q15) _
                                   (@Tropic.Mag.plus q7 q20 _ _ q23 _ (@Tropic.Mag.weak q7 q20 _ q8 q9 _ (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl) q13 _ (Tropic.spot_intro q7 q20 13 q13 25 rfl rfl) q49 q15 (Tropic.Mag.twoMark q7 (v G))))
                                   (@Tropic.checked q7 q20 _ 25 rfl rfl)) :); have q68 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q20 0 q10 25 rfl rfl) q27 :); have q94 := (fun (q48 : Tropic.Cmp q7 q8 q9 q18) =>
                                   have q59 := (fun (q57 : ¬Tropic.Good q7 false false q17) => Tropic.Step.cmp_link _ _ _ _ q48 q15 (Tropic.Op.maxComp q7 x y q57) :); have q60 := (Tropic.Step.of_zero _ _ true
                                   (Classical.byContradiction q59) :); have q61 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q7 q20 4 q17 25 rfl rfl) q60 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 25 4))) q61 (Tropic.Pack.spot (Nat.pow 25 9)) q62 :); have q64 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q56) _ q63 :);
                                   have q70 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q7 q20 4 q17 25 rfl rfl) (Classical.byContradiction q59) :); have q71 := (Tropic.Lin.plus _ _ _ _ _ q40 (Tropic.Pack.spot
                                   (Nat.pow 25 4)) q70 :); have q74 := (fun (q66 : Tropic.Good q7 false false q19) => have q67 := (Tropic.Lin.ofGood _ _ false q9 true _ _ (Tropic.spot_intro q7 q20 9 q19 25 rfl rfl) q66 :);
                                   have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q67 (Tropic.Pack.spot (Nat.pow 25 0)) q68 :); (Tropic.Lin.finish q7 q20 false q9 false (Tropic.Pack.spot
                                   (Nat.pow 25 1)) (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot
                                   (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.spot (Nat.pow 25 11)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 25 5))))))) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.spot (Nat.pow 25 0))))
                                   (Tropic.Lin.plus _ _ _ _ _ q71 _ q69) 0 q72 q15 :) :); have q76 := (fun (q65 : Tropic.Cmp q7 q8 q18 q16) => Tropic.Step.cmp_link _ _ _ _ q65 (Tropic.Step.cmp_link _ _ _ _ q48 q15)
                                   (Tropic.Op.maxComp q7 q2 q3 q74) :); have q77 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q20 2 q16 25 rfl rfl) q76 :); have q81 := (fun (q78 : Tropic.Promo q7 true q18 q10) =>
                                   have q79 := (Tropic.Step.cmp_link _ q8 _ _ (Tropic.Step.promo_cmp _ _ _ _ q78) (Tropic.Step.cmp_link _ _ _ _ q48 q15) :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                   (Tropic.spot_intro q7 q20 0 q10 25 rfl rfl) _ _ (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl) q27 q79 _ (@Tropic.Mag.plus q7 q20 q8 _ (@Tropic.Mag.weak q7 q20 q8 q8 q9 _
                                   (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl) q18 _ (Tropic.spot_intro q7 q20 7 q18 25 rfl rfl) q48 q15 (@Tropic.Mag.rootMark q7 q8)) _ (@Tropic.Mag.weak q7 q20 q8 q8 q18 _
                                   (Tropic.spot_intro q7 q20 7 q18 25 rfl rfl) q10 _ (Tropic.spot_intro q7 q20 0 q10 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q78) (Tropic.Step.cmp_link _ _ _ _ q48 q15) (@Tropic.Mag.rootMark q7 q8)))
                                   (@Tropic.checked q7 q20 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q80 :) :); have q82 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q10 25 rfl rfl) q81 :); have q88 := (fun
                                   (q86 : Tropic.Good q7 true true q18) => have q87 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q7 x y) q86 :); (Tropic.Step.cmp_link _ _ _ _ q48 q15 q87 :) :); have q90 := (fun
                                   (q52 : ¬Tropic.Promo q7 false q18 q13) => have q83 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q20 13 q13 25 rfl rfl) q52 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 25 0))) q82 (Tropic.Pack.spot (Nat.pow 25 13)) q83 :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) q77 _ q84 :);
                                   (Tropic.Lin.finish q7 q20 true q18 true (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.spot_intro q7 q20 7 q18 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13))
                                   (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.spot (Nat.pow 25 9))))
                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.spot (Nat.pow 25 13)))))
                                   (Tropic.Lin.plus _ _ _ _ _ q64 _ q85) 0 (@Tropic.checked q7 q20 _ 25 rfl rfl) q88 :) :); have q91 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q90) :);
                                   have q92 := (Tropic.Step.cmp_link _ q8 _ _ q91 (Tropic.Step.cmp_link _ _ _ _ q48 q15) :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 13 q13 25 rfl rfl) _ _
                                   (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl) q51 q92 _ (@Tropic.Mag.plus q7 q20 q8 _ (@Tropic.Mag.weak q7 q20 q8 q8 q9 _ (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl) q18 _
                                   (Tropic.spot_intro q7 q20 7 q18 25 rfl rfl) q48 q15 (@Tropic.Mag.rootMark q7 q8)) _ (@Tropic.Mag.weak q7 q20 q8 q8 q18 _ (Tropic.spot_intro q7 q20 7 q18 25 rfl rfl) q13 _
                                   (Tropic.spot_intro q7 q20 13 q13 25 rfl rfl) q91 (Tropic.Step.cmp_link _ _ _ _ q48 q15) (@Tropic.Mag.rootMark q7 q8))) (@Tropic.checked q7 q20 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q93 :) :);
                                   have q95 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q20 7 q18 25 rfl rfl) q94 :); have q96 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q9 _ q47) (Tropic.Pack.spot
                                   (Nat.pow 25 7)) q95 :); have q98 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q20 13 q13 25 rfl rfl) q51 :); have q101 := (fun (q44 : ¬Tropic.Cmp q7 q8 q9 q16) =>
                                   have q97 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q20 2 q16 25 rfl rfl) q44 :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) q97
                                   (Tropic.Pack.spot (Nat.pow 25 13)) q98 :); (Tropic.Lin.finish q7 q20 false q9 false (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))))) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.plus
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.spot (Nat.pow 25 13)))) (Tropic.Lin.plus _ _ _ _ _ q96 _ q99) 0 (@Tropic.checked q7 q20 _ 25 rfl rfl) q15 :) :); have q103 := (fun
                                   (q43 : ¬Tropic.Good q7 false false q19) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q101) q15 (Tropic.Op.maxComp q7 q2 q3 q43) :); have q104 := (Tropic.Lin.ofGood _ _ false q9 true _ _
                                   (Tropic.spot_intro q7 q20 9 q19 25 rfl rfl) (Classical.byContradiction q103) :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q104 (Tropic.Pack.spot
                                   (Nat.pow 25 0)) q68 :); have q107 := (fun (q35 : Tropic.Good q7 false false q17) => have q41 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q7 q20 4 q17 25 rfl rfl) q35 :);
                                   have q42 := (Tropic.Lin.plus _ _ _ _ _ q40 (Tropic.Pack.spot (Nat.pow 25 4)) q41 :); (Tropic.Lin.finish q7 q20 false q9 false (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl)
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 25 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))
                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))))) (Tropic.Pack.spot
                                   (Nat.pow 25 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q105) 0 q72 q15 :) :);
                                   have q108 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q7 x y q107) :); have q109 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q7 q20 7 q18 25 rfl rfl) q108 :);
                                   have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 4)) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q109 :); have q111 := (Tropic.Step.of_zero _ _ true
                                   (Classical.byContradiction q103) :); have q112 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q7 q20 9 q19 25 rfl rfl) q111 :); have q115 := (Tropic.Step.cmp_link _ _ _ _
                                   (Classical.byContradiction q101) q15 :); have q118 := (fun (q114 : Tropic.Promo q7 true q16 q13) => have q116 := (Tropic.Step.cmp_link _ q8 _ _ (Tropic.Step.promo_cmp _ _ _ _ q114) q115 :);
                                   have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 13 q13 25 rfl rfl) _ _ (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl) q51 q116 _ (@Tropic.Mag.plus q7 q20 q8 _
                                   (@Tropic.Mag.weak q7 q20 q8 q8 q9 _ (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl) q16 _ (Tropic.spot_intro q7 q20 2 q16 25 rfl rfl) (Classical.byContradiction q101) q15 (@Tropic.Mag.rootMark q7 q8)) _
                                   (@Tropic.Mag.weak q7 q20 q8 q8 q16 _ (Tropic.spot_intro q7 q20 2 q16 25 rfl rfl) q13 _ (Tropic.spot_intro q7 q20 13 q13 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q114) q115 (@Tropic.Mag.rootMark q7 q8)))
                                   (@Tropic.checked q7 q20 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q117 :) :); have q119 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q20 13 q13 25 rfl rfl) q118 :); have q126 := (fun
                                   (q123 : Tropic.Good q7 true true q16) => have q124 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q7 q2 q3) q123 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q101) q15 q124 :) :);
                                   have q128 := (fun (q28 : ¬Tropic.Cmp q7 q8 q16 q10) => have q113 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q20 0 q10 25 rfl rfl) q28 :); have q120 := (Tropic.Lin.plus _ _ _ _
                                   (Tropic.Pack.spot (Nat.pow 25 0)) q113 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))) q119 :); have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 25 9))) q112 _ q120 :); have q122 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q33 _ q110) _ q121 :); (Tropic.Lin.finish q7 q20 true q16 true (Tropic.Pack.spot (Nat.pow 25 2))
                                   (Tropic.spot_intro q7 q20 2 q16 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4))
                                   (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot
                                   (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 25 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))))))
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))))) q122 0 (@Tropic.checked q7 q20 _ 25 rfl rfl) q126 :) :); have q129 := (Tropic.Step.cmp_link _ _ _ _
                                   (Classical.byContradiction q128) q115 :); have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 25 rfl rfl) q27 q129 _
                                   (@Tropic.Mag.plus q7 q20 q8 _ (@Tropic.Mag.weak q7 q20 q8 q8 q9 _ (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl) q16 _ (Tropic.spot_intro q7 q20 2 q16 25 rfl rfl) (Classical.byContradiction q101) q15
                                   (@Tropic.Mag.rootMark q7 q8)) _ (@Tropic.Mag.weak q7 q20 q8 q8 q16 _ (Tropic.spot_intro q7 q20 2 q16 25 rfl rfl) q10 _ (Tropic.spot_intro q7 q20 0 q10 25 rfl rfl) (Classical.byContradiction q128) q115
                                   (@Tropic.Mag.rootMark q7 q8))) (@Tropic.checked q7 q20 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q130 :)
                                 exact Classical.byContradiction q131)

set_option maxHeartbeats 4000000 in
theorem res_min (hx : G.Mod x) (hy : G.Mod y) :
    G.res (min x y) = min (G.res x) (G.res y) := by
  apply res_eq; rw [R.val_min]; (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := R.val (res G x)
                                 let q3 := R.val (res G y)
                                 let q4 := min q2 q3
                                 have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                 let q8 := Tropic.Step.two q7
                                 let q9 := min x y - q4
                                 let q10 := x - q2
                                 let q13 := y - q3
                                 have q14 := @Iff.mp _ (¬Tropic.Cmp q7 (v G) (Tropic.Step.one q7) q13) (@Iff.refl _) (Tropic.Op.impApp _ _ (@res_approx G y) hy)
                                 let q16 := Tropic.Op.sub q7 q3 q4
                                 let q17 := Tropic.Op.sub q7 x (min x y)
                                 let q18 := Tropic.Op.sub q7 y (min x y)
                                 let q19 := Tropic.Op.sub q7 q2 q4
                                 let q20 : (Tropic.Basis q7) := { base := 25, env := Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q10) (Tropic.fork q7 1 (fun h => q9) fun h => q16)) (Tropic.fork q7 4 (Tropic.fork q7 3
                                                                    (fun h => Tropic.Step.one q7) fun h => q17) (Tropic.fork q7 5 (fun h => min x y) fun h => x))) (Tropic.fork q7 9 (Tropic.fork q7 7 (fun h => q18) (Tropic.fork q7 8
                                   (fun h => y) fun h => q19)) (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => q4) fun h => q2) (Tropic.fork q7 12 (fun h => q3) fun h => q13))) }
                                 have q21 := Tropic.spot_intro q7 q20 3 (Tropic.Step.one q7) 25 rfl rfl
                                 have q22 := @Iff.mp _ (¬Tropic.Cmp q7 (v G) (Tropic.Step.one q7) q10) (@Iff.refl _) (Tropic.Op.impApp _ _ (@res_approx G x) hx)
                                 have q25 := Tropic.checked q7 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 25 1)))))) 25 rfl rfl
                                 have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 q17 _ (@Tropic.spot_intro q7 q20 4 q17 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 5 _ 25 rfl rfl) x _
                                   (@Tropic.spot_intro q7 q20 6 x 25 rfl rfl) (@Tropic.Op.subRow q7 x _))) _ (@Tropic.Lin.rzPlus q7 q20 _ (@Tropic.Lin.radd q7 q20 q18 _ (@Tropic.spot_intro q7 q20 7 q18 25 rfl rfl) _ _
                                   (@Tropic.spot_intro q7 q20 5 _ 25 rfl rfl) y _ (@Tropic.spot_intro q7 q20 8 y 25 rfl rfl) (@Tropic.Op.subRow q7 y _)) _ (@Tropic.Lin.radd q7 q20 q19 _ (@Tropic.spot_intro q7 q20 9 q19 25 rfl rfl) q4 _
                                   (@Tropic.spot_intro q7 q20 10 q4 25 rfl rfl) q2 _ (@Tropic.spot_intro q7 q20 11 q2 25 rfl rfl) (@Tropic.Op.subRow q7 q2 q4)))
                                 have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q20 0 q10 25 rfl rfl) _ _ (Tropic.spot_intro q7 q20 11 q2 25 rfl rfl) _ _ (Tropic.spot_intro q7 q20 6 x 25 rfl rfl) (Tropic.Op.subRow q7 x q2)
                                 have q31 := Tropic.Lin.rzPlus _ _ _ q30 _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 q13 _ (@Tropic.spot_intro q7 q20 13 q13 25 rfl rfl) q3 _ (@Tropic.spot_intro q7 q20 12 q3 25 rfl rfl) y _
                                   (@Tropic.spot_intro q7 q20 8 y 25 rfl rfl) (@Tropic.Op.subRow q7 y q3)))
                                 have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 q16 _ (Tropic.spot_intro q7 q20 2 q16 25 rfl rfl) q4 _ (@Tropic.spot_intro q7 q20 10 q4 25 rfl rfl) q3 _
                                   (@Tropic.spot_intro q7 q20 12 q3 25 rfl rfl) (@Tropic.Op.subRow q7 q3 q4))) _ q31
                                 have q33 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q32)
                                 have q34 := Tropic.Lin.ofGood _ _ true q16 false _ _ (Tropic.spot_intro q7 q20 4 q17 25 rfl rfl) (Tropic.Op.minX q7 x y)
                                 have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q20 4 q17 25 rfl rfl) _ _ (Tropic.spot_intro q7 q20 5 (min x y) 25 rfl rfl) _ _ (Tropic.spot_intro q7 q20 6 x 25 rfl rfl) (Tropic.Op.subRow q7 x
                                   (min x y))
                                 have q37 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 q19 _ (@Tropic.spot_intro q7 q20 9 q19 25 rfl rfl) q4 _ (@Tropic.spot_intro q7 q20 10 q4 25 rfl rfl) q2 _
                                   (Tropic.spot_intro q7 q20 11 q2 25 rfl rfl) (@Tropic.Op.subRow q7 q2 q4)))
                                 have q38 := Tropic.Lin.rzPlus _ _ _ q37 _ (@Tropic.Lin.rzPlus q7 q20 _ (@Tropic.Lin.radd q7 q20 q9 _ (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl) q4 _ (@Tropic.spot_intro q7 q20 10 q4 25 rfl rfl) _ _
                                   (Tropic.spot_intro q7 q20 5 (min x y) 25 rfl rfl) (@Tropic.Op.subRow q7 _ q4)) _ (@Tropic.Lin.rzNeg q7 q20 _ q30))
                                 have q43 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q20 7 q18 25 rfl rfl) _ _ (Tropic.spot_intro q7 q20 5 (min x y) 25 rfl rfl) _ _ (Tropic.spot_intro q7 q20 8 y 25 rfl rfl) (Tropic.Op.subRow q7 y
                                   (min x y))
                                 have q44 := Tropic.Lin.rzPlus _ _ _ q43 _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 q16 _ (Tropic.spot_intro q7 q20 2 q16 25 rfl rfl) q4 _ (@Tropic.spot_intro q7 q20 10 q4 25 rfl rfl) q3 _
                                   (@Tropic.spot_intro q7 q20 12 q3 25 rfl rfl) (@Tropic.Op.subRow q7 q3 q4)))
                                 have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl) _ _ (Tropic.spot_intro q7 q20 10 q4 25 rfl rfl) _ _ (Tropic.spot_intro q7 q20 5 (min x y) 25 rfl rfl) (Tropic.Op.subRow q7
                                   (min x y) q4)
                                 have q46 := Tropic.Lin.rzPlus _ _ _ q45 _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 q13 _ (@Tropic.spot_intro q7 q20 13 q13 25 rfl rfl) q3 _ (@Tropic.spot_intro q7 q20 12 q3 25 rfl rfl) y _
                                   (Tropic.spot_intro q7 q20 8 y 25 rfl rfl) (@Tropic.Op.subRow q7 y q3)))
                                 have q47 := Tropic.Lin.ofZero _ _ false q9 _ (Tropic.Lin.rzPlus _ _ _ q44 _ q46)
                                 have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ q43) _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 q19 _ (Tropic.spot_intro q7 q20 9 q19 25 rfl rfl) q4 _
                                   (Tropic.spot_intro q7 q20 10 q4 25 rfl rfl) q2 _ (Tropic.spot_intro q7 q20 11 q2 25 rfl rfl) (@Tropic.Op.subRow q7 q2 q4)))
                                 have q54 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q20 2 q16 25 rfl rfl) _ _ (Tropic.spot_intro q7 q20 10 q4 25 rfl rfl) _ _ (Tropic.spot_intro q7 q20 12 q3 25 rfl rfl) (Tropic.Op.subRow q7 q3 q4)
                                 have q55 := Tropic.Lin.rzPlus _ _ _ q54 _ (@Tropic.Lin.rzPlus q7 q20 _ (@Tropic.Lin.rzNeg q7 q20 _ q30) _ (@Tropic.Lin.radd q7 q20 q13 _ (Tropic.spot_intro q7 q20 13 q13 25 rfl rfl) q3 _
                                   (Tropic.spot_intro q7 q20 12 q3 25 rfl rfl) y _ (Tropic.spot_intro q7 q20 8 y 25 rfl rfl) (@Tropic.Op.subRow q7 y q3)))
                                 have q56 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q36 _ q53) _ q55
                                 have q62 := Tropic.Lin.ofGood _ _ true q18 false _ _ (Tropic.spot_intro q7 q20 9 q19 25 rfl rfl) (Tropic.Op.minX q7 q2 q3)
                                 have q72 := Tropic.checked q7 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4))
                                   (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot
                                   (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.spot (Nat.pow 25 10)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 25 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.swap
                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 1)) 1))) 25 rfl rfl
                                 have q131 := fun (q1 : ¬AlmostEq (v G) (min x y) q4) => have q12 := (fun (q11 : ¬Tropic.Cmp q7 (v G) (Tropic.Step.one q7) q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :);
                                   have q15 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q12) (Tropic.Step.cmp_z _ _ _ _ q14) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl)
                                   (Classical.byContradiction q12) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.rootMark q7 (v G)) :); have q27 := (fun (q5 : Tropic.Cmp q7 q8 q9 q10) => have q24 := (Tropic.Mag.weak _ _ _ _ _ _
                                   (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl) _ _ (Tropic.spot_intro q7 q20 0 q10 25 rfl rfl) q5 q15 (Tropic.Mag.twoMark q7 (v G)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                   (Tropic.spot_intro q7 q20 0 q10 25 rfl rfl) _ _ q21 q22 (Tropic.Step.cmp_link _ _ _ _ q5 q15) _ (Tropic.Mag.plus _ _ _ _ q23 _ q24) q25 :); (Tropic.Mag.finish _ _ q26 :) :); have q51 := (fun
                                   (q49 : Tropic.Cmp q7 q8 q9 q13) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q7 q20 _ _ q13 _ (Tropic.spot_intro q7 q20 13 q13 25 rfl rfl) _ _ q21 q14 (@Tropic.Step.cmp_link q7 q8 q9 q13 q49 q15) _
                                   (@Tropic.Mag.plus q7 q20 _ _ q23 _ (@Tropic.Mag.weak q7 q20 _ q8 q9 _ (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl) q13 _ (Tropic.spot_intro q7 q20 13 q13 25 rfl rfl) q49 q15 (Tropic.Mag.twoMark q7 (v G))))
                                   (@Tropic.checked q7 q20 _ 25 rfl rfl)) :); have q68 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q20 0 q10 25 rfl rfl) q27 :); have q94 := (fun (q48 : Tropic.Cmp q7 q8 q9 q18) =>
                                   have q59 := (fun (q57 : ¬Tropic.Good q7 false false q17) => Tropic.Step.cmp_link _ _ _ _ q48 q15 (Tropic.Op.minComp q7 x y q57) :); have q60 := (Tropic.Step.of_zero _ _ true
                                   (Classical.byContradiction q59) :); have q61 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q7 q20 4 q17 25 rfl rfl) q60 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 25 4))) q61 (Tropic.Pack.spot (Nat.pow 25 9)) q62 :); have q64 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q56) _ q63 :);
                                   have q70 := (Tropic.Lin.ofGood _ _ false q9 true _ _ (Tropic.spot_intro q7 q20 4 q17 25 rfl rfl) (Classical.byContradiction q59) :); have q71 := (Tropic.Lin.plus _ _ _ _ _
                                   (Tropic.Lin.ofZero _ _ false q9 _ q38) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) q70 :); have q74 := (fun (q66 : Tropic.Good q7 false false q19) => have q67 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
                                   (Tropic.spot_intro q7 q20 9 q19 25 rfl rfl) q66 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 9)) q67 (Tropic.Pack.spot (Nat.pow 25 0)) q68 :);
                                   (Tropic.Lin.finish q7 q20 false q9 false (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Lin.plus _ _ _ _ _ q71 _ q69) 0 q72 q15 :) :); have q76 := (fun (q65 : Tropic.Cmp q7 q8 q18 q16) => Tropic.Step.cmp_link _ _ _ _ q65
                                   (Tropic.Step.cmp_link _ _ _ _ q48 q15) (Tropic.Op.minComp q7 q2 q3 q74) :); have q77 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q20 2 q16 25 rfl rfl) q76 :); have q81 := (fun
                                   (q78 : Tropic.Promo q7 false q18 q10) => have q79 := (Tropic.Step.cmp_link _ q8 _ _ (Tropic.Step.promo_cmp _ _ _ _ q78) (Tropic.Step.cmp_link _ _ _ _ q48 q15) :);
                                   have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q10 25 rfl rfl) _ _ (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl) q27 q79 _ (@Tropic.Mag.plus q7 q20 q8 _
                                   (@Tropic.Mag.weak q7 q20 q8 q8 q9 _ (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl) q18 _ (Tropic.spot_intro q7 q20 7 q18 25 rfl rfl) q48 q15 (@Tropic.Mag.rootMark q7 q8)) _ (@Tropic.Mag.weak q7 q20 q8 q8 q18 _
                                   (Tropic.spot_intro q7 q20 7 q18 25 rfl rfl) q10 _ (Tropic.spot_intro q7 q20 0 q10 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q78) (Tropic.Step.cmp_link _ _ _ _ q48 q15) (@Tropic.Mag.rootMark q7 q8)))
                                   (@Tropic.checked q7 q20 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q80 :) :); have q82 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q10 25 rfl rfl) q81 :); have q88 := (fun
                                   (q86 : Tropic.Good q7 true true q18) => have q87 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minY q7 x y) q86 :); (Tropic.Step.cmp_link _ _ _ _ q48 q15 q87 :) :); have q90 := (fun
                                   (q52 : ¬Tropic.Promo q7 true q18 q13) => have q83 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q20 13 q13 25 rfl rfl) q52 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                   (Nat.pow 25 0)) q82 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))) q83 :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) q77 _ q84 :);
                                   (Tropic.Lin.finish q7 q20 true q18 true (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.spot_intro q7 q20 7 q18 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13))
                                   (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.spot (Nat.pow 25 9))))
                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))))))
                                   (Tropic.Lin.plus _ _ _ _ _ q64 _ q85) 0 (@Tropic.checked q7 q20 _ 25 rfl rfl) q88 :) :); have q91 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q90) :);
                                   have q92 := (Tropic.Step.cmp_link _ q8 _ _ q91 (Tropic.Step.cmp_link _ _ _ _ q48 q15) :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 13 q13 25 rfl rfl) _ _
                                   (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl) q51 q92 _ (@Tropic.Mag.plus q7 q20 q8 _ (@Tropic.Mag.weak q7 q20 q8 q8 q9 _ (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl) q18 _
                                   (Tropic.spot_intro q7 q20 7 q18 25 rfl rfl) q48 q15 (@Tropic.Mag.rootMark q7 q8)) _ (@Tropic.Mag.weak q7 q20 q8 q8 q18 _ (Tropic.spot_intro q7 q20 7 q18 25 rfl rfl) q13 _
                                   (Tropic.spot_intro q7 q20 13 q13 25 rfl rfl) q91 (Tropic.Step.cmp_link _ _ _ _ q48 q15) (@Tropic.Mag.rootMark q7 q8))) (@Tropic.checked q7 q20 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q93 :) :);
                                   have q95 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q20 7 q18 25 rfl rfl) q94 :); have q96 := (Tropic.Lin.plus _ _ _ _ _ q47 (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 25 7))) q95 :); have q98 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q20 13 q13 25 rfl rfl) q51 :); have q101 := (fun (q42 : ¬Tropic.Cmp q7 q8 q9 q16) =>
                                   have q97 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q20 2 q16 25 rfl rfl) q42 :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 2)) q97 (Tropic.Pack.spot
                                   (Nat.pow 25 13)) q98 :); (Tropic.Lin.finish q7 q20 false q9 false (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.swap
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 13)))) (Tropic.Lin.plus _ _ _ _ _ q96 _ q99) 0 (@Tropic.checked q7 q20 _ 25 rfl rfl) q15 :) :); have q103 := (fun
                                   (q41 : ¬Tropic.Good q7 false false q19) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q101) q15 (Tropic.Op.minComp q7 q2 q3 q41) :); have q104 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
                                   (Tropic.spot_intro q7 q20 9 q19 25 rfl rfl) (Classical.byContradiction q103) :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 9)) q104 (Tropic.Pack.spot (Nat.pow 25 0)) q68 :);
                                   have q107 := (fun (q35 : Tropic.Good q7 false false q17) => have q39 := (Tropic.Lin.ofGood _ _ false q9 true _ _ (Tropic.spot_intro q7 q20 4 q17 25 rfl rfl) q35 :); have q40 := (Tropic.Lin.plus _ _ _ _ _
                                   (Tropic.Lin.ofZero _ _ false q9 _ q38) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) q39 :); (Tropic.Lin.finish q7 q20 false q9 false (Tropic.Pack.spot (Nat.pow 25 1))
                                   (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot
                                   (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 25 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 0))))
                                   (Tropic.Lin.plus _ _ _ _ _ q40 _ q105) 0 q72 q15 :) :); have q108 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q7 x y q107) :); have q109 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _
                                   (Tropic.spot_intro q7 q20 7 q18 25 rfl rfl) q108 :); have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 4)) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q109 :);
                                   have q111 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q103) :); have q112 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q7 q20 9 q19 25 rfl rfl) q111 :);
                                   have q115 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q101) q15 :); have q118 := (fun (q114 : Tropic.Promo q7 false q16 q13) => have q116 := (Tropic.Step.cmp_link _ q8 _ _
                                   (Tropic.Step.promo_cmp _ _ _ _ q114) q115 :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 13 q13 25 rfl rfl) _ _ (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl) q51 q116 _
                                   (@Tropic.Mag.plus q7 q20 q8 _ (@Tropic.Mag.weak q7 q20 q8 q8 q9 _ (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl) q16 _ (Tropic.spot_intro q7 q20 2 q16 25 rfl rfl) (Classical.byContradiction q101) q15
                                   (@Tropic.Mag.rootMark q7 q8)) _ (@Tropic.Mag.weak q7 q20 q8 q8 q16 _ (Tropic.spot_intro q7 q20 2 q16 25 rfl rfl) q13 _ (Tropic.spot_intro q7 q20 13 q13 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q114) q115
                                   (@Tropic.Mag.rootMark q7 q8))) (@Tropic.checked q7 q20 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q117 :) :); have q119 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                   (Tropic.spot_intro q7 q20 13 q13 25 rfl rfl) q118 :); have q126 := (fun (q123 : Tropic.Good q7 true true q16) => have q124 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minY q7 q2 q3) q123 :);
                                   (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q101) q15 q124 :) :); have q128 := (fun (q28 : ¬Tropic.Cmp q7 q8 q16 q10) => have q113 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                   (Tropic.spot_intro q7 q20 0 q10 25 rfl rfl) q28 :); have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q113 (Tropic.Pack.spot (Nat.pow 25 13)) q119 :);
                                   have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q112 _ q120 :); have q122 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q33 _ q110) _ q121 :);
                                   (Tropic.Lin.finish q7 q20 true q16 true (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q7 q20 2 q16 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13))
                                   (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))))
                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.spot (Nat.pow 25 13))))) q122 0
                                   (@Tropic.checked q7 q20 _ 25 rfl rfl) q126 :) :); have q129 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q128) q115 :); have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                   (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 25 rfl rfl) q27 q129 _ (@Tropic.Mag.plus q7 q20 q8 _ (@Tropic.Mag.weak q7 q20 q8 q8 q9 _
                                   (Tropic.spot_intro q7 q20 1 q9 25 rfl rfl) q16 _ (Tropic.spot_intro q7 q20 2 q16 25 rfl rfl) (Classical.byContradiction q101) q15 (@Tropic.Mag.rootMark q7 q8)) _ (@Tropic.Mag.weak q7 q20 q8 q8 q16 _
                                   (Tropic.spot_intro q7 q20 2 q16 25 rfl rfl) q10 _ (Tropic.spot_intro q7 q20 0 q10 25 rfl rfl) (Classical.byContradiction q128) q115 (@Tropic.Mag.rootMark q7 q8))) (@Tropic.checked q7 q20 _ 25 rfl rfl) :);
                                   (Tropic.Mag.finish _ _ q130 :)
                                 exact Classical.byContradiction q131)

set_option maxHeartbeats 4000000 in
theorem res_abs (hx : G.Mod x) : G.res |x| = |G.res x| := by
  apply res_eq; rw [R.val_abs]; (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := R.val (res G x)
                                 let q3 := |q2|
                                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                 let q7 := Tropic.Step.two q6
                                 let q8 := |x| - q3
                                 let q9 := x - q2
                                 have q12 := @Iff.mp _ (¬Tropic.Cmp q6 (v G) (Tropic.Step.one q6) q9) (@Iff.refl _) (Tropic.Op.impApp _ _ (@res_approx G x) hx)
                                 let q14 := Tropic.Op.neg q6 q2
                                 let q15 := Tropic.Op.sub q6 q3 q14
                                 let q16 := Tropic.Op.neg q6 x
                                 let q17 := Tropic.Op.sub q6 |x| x
                                 let q18 := Tropic.Op.sub q6 |x| q16
                                 let q19 := Tropic.Op.sub q6 q3 q2
                                 let q20 : (Tropic.Basis q6) := { base := 31, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q9) (Tropic.fork q6 1 (fun h => q8) fun h => q15)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                                                    (fun h => Tropic.Step.one q6) fun h => q16) (Tropic.fork q6 5 (fun h => x) fun h => Tropic.Step.zero q6))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q17)
                                   (Tropic.fork q6 8 (fun h => |x|) fun h => q18)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q14) fun h => q2) (Tropic.fork q6 12 (fun h => q19) fun h => q3))) }
                                 have q21 := Tropic.spot_intro q6 q20 3 (Tropic.Step.one q6) 31 rfl rfl
                                 have q24 := Tropic.checked q6 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 31 1)))))) 31 rfl rfl
                                 have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q20 9 q18 31 rfl rfl) _ _ (Tropic.spot_intro q6 q20 4 q16 31 rfl rfl) _ _ (Tropic.spot_intro q6 q20 8 (|x|) 31 rfl rfl) (Tropic.Op.subRow q6
                                   (|x|) q16)
                                 have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 q17 _ (Tropic.spot_intro q6 q20 7 q17 31 rfl rfl) x _ (@Tropic.spot_intro q6 q20 5 x 31 rfl rfl) _ _
                                   (@Tropic.spot_intro q6 q20 8 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ x))) _ q28
                                 have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 q16 _ (@Tropic.spot_intro q6 q20 4 q16 31 rfl rfl) x _ (@Tropic.spot_intro q6 q20 5 x 31 rfl rfl) _ _
                                   (@Tropic.spot_intro q6 q20 6 _ 31 rfl rfl) (@Tropic.Op.negRow q6 x))) _ q29
                                 have q31 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 q9 _ (Tropic.spot_intro q6 q20 0 q9 31 rfl rfl) q2 _ (@Tropic.spot_intro q6 q20 11 q2 31 rfl rfl) x _
                                   (@Tropic.spot_intro q6 q20 5 x 31 rfl rfl) (@Tropic.Op.subRow q6 x q2))) 2
                                 have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 q15 _ (@Tropic.spot_intro q6 q20 2 q15 31 rfl rfl) q14 _ (@Tropic.spot_intro q6 q20 10 q14 31 rfl rfl) q3 _
                                   (@Tropic.spot_intro q6 q20 13 q3 31 rfl rfl) (@Tropic.Op.subRow q6 q3 q14))) _ q31
                                 have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q20 _ (@Tropic.Lin.radd q6 q20 q14 _ (@Tropic.spot_intro q6 q20 10 q14 31 rfl rfl) q2 _ (@Tropic.spot_intro q6 q20 11 q2 31 rfl rfl) _ _
                                   (@Tropic.spot_intro q6 q20 6 _ 31 rfl rfl) (@Tropic.Op.negRow q6 q2)) _ (@Tropic.Lin.radd q6 q20 q19 _ (@Tropic.spot_intro q6 q20 12 q19 31 rfl rfl) q2 _ (@Tropic.spot_intro q6 q20 11 q2 31 rfl rfl) q3 _
                                   (@Tropic.spot_intro q6 q20 13 q3 31 rfl rfl) (@Tropic.Op.subRow q6 q3 q2))) _ q32
                                 have q34 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q30 _ q33)
                                 have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 q14 _ (@Tropic.spot_intro q6 q20 10 q14 31 rfl rfl) q2 _ (@Tropic.spot_intro q6 q20 11 q2 31 rfl rfl) _ _
                                   (@Tropic.spot_intro q6 q20 6 _ 31 rfl rfl) (@Tropic.Op.negRow q6 q2))) _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 q19 _ (@Tropic.spot_intro q6 q20 12 q19 31 rfl rfl) q2 _
                                   (@Tropic.spot_intro q6 q20 11 q2 31 rfl rfl) q3 _ (@Tropic.spot_intro q6 q20 13 q3 31 rfl rfl) (@Tropic.Op.subRow q6 q3 q2)))
                                 have q38 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q20 2 q15 31 rfl rfl) _ _ (Tropic.spot_intro q6 q20 10 q14 31 rfl rfl) _ _ (Tropic.spot_intro q6 q20 13 q3 31 rfl rfl) (Tropic.Op.subRow q6 q3 q14)
                                 have q39 := Tropic.Lin.rzPlus _ _ _ q38 _ (@Tropic.Lin.rzTimes q6 q20 _ (@Tropic.Lin.radd q6 q20 q9 _ (Tropic.spot_intro q6 q20 0 q9 31 rfl rfl) q2 _ (@Tropic.spot_intro q6 q20 11 q2 31 rfl rfl) x _
                                   (Tropic.spot_intro q6 q20 5 x 31 rfl rfl) (@Tropic.Op.subRow q6 x q2)) 2)
                                 have q40 := Tropic.Lin.ofZero _ _ true x _ (Tropic.Lin.rzPlus _ _ _ q37 _ q39)
                                 have q41 := Tropic.spot_intro q6 q20 6 (Tropic.Step.zero q6) 31 rfl rfl
                                 have q42 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                                 have q43 := Tropic.Lin.ofGood _ _ _ x _ _ _ q41 (Tropic.Step.of_zero _ _ true q42)
                                 have q44 := Tropic.Lin.plus _ _ _ _ _ q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) q43
                                 have q45 := Tropic.Lin.ofGood _ _ true x false _ _ (Tropic.spot_intro q6 q20 12 q19 31 rfl rfl) (Tropic.Op.maxX q6 q2 q14)
                                 have q48 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q20 4 q16 31 rfl rfl) _ _ (Tropic.spot_intro q6 q20 5 x 31 rfl rfl) _ _ q41 (Tropic.Op.negRow q6 x)
                                 have q49 := Tropic.Lin.rzPlus _ _ _ q48 _ (@Tropic.Lin.rzPlus q6 q20 _ (@Tropic.Lin.radd q6 q20 q17 _ (Tropic.spot_intro q6 q20 7 q17 31 rfl rfl) x _ (Tropic.spot_intro q6 q20 5 x 31 rfl rfl) _ _
                                   (Tropic.spot_intro q6 q20 8 (|x|) 31 rfl rfl) (@Tropic.Op.subRow q6 _ x)) _ (@Tropic.Lin.rzNeg q6 q20 _ q28))
                                 have q50 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ q41 (Tropic.Step.of_zero _ _ false q42)
                                 have q51 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q49) (Tropic.Pack.spot (Nat.pow 31 6)) q50
                                 have q66 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q20 7 q17 31 rfl rfl) _ _ (Tropic.spot_intro q6 q20 5 x 31 rfl rfl) _ _ (Tropic.spot_intro q6 q20 8 (|x|) 31 rfl rfl) (Tropic.Op.subRow q6 (|x|) x)
                                 have q67 := Tropic.Lin.rzPlus _ _ _ q66 _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 q19 _ (Tropic.spot_intro q6 q20 12 q19 31 rfl rfl) q2 _ (@Tropic.spot_intro q6 q20 11 q2 31 rfl rfl) q3 _
                                   (Tropic.spot_intro q6 q20 13 q3 31 rfl rfl) (@Tropic.Op.subRow q6 q3 q2)))
                                 have q68 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q20 0 q9 31 rfl rfl) _ _ (Tropic.spot_intro q6 q20 11 q2 31 rfl rfl) _ _ (Tropic.spot_intro q6 q20 5 x 31 rfl rfl) (Tropic.Op.subRow q6 x q2)
                                 have q69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 q8 _ (Tropic.spot_intro q6 q20 1 q8 31 rfl rfl) q3 _ (Tropic.spot_intro q6 q20 13 q3 31 rfl rfl) _ _
                                   (Tropic.spot_intro q6 q20 8 (|x|) 31 rfl rfl) (@Tropic.Op.subRow q6 _ q3))) _ q68
                                 have q70 := Tropic.Lin.ofZero _ _ false q8 _ (Tropic.Lin.rzPlus _ _ _ q67 _ q69)
                                 have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 q8 _ (Tropic.spot_intro q6 q20 1 q8 31 rfl rfl) q3 _ (Tropic.spot_intro q6 q20 13 q3 31 rfl rfl) _ _
                                   (Tropic.spot_intro q6 q20 8 (|x|) 31 rfl rfl) (@Tropic.Op.subRow q6 _ q3))) _ (@Tropic.Lin.rzNeg q6 q20 _ q68)
                                 have q92 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q20 _ q38) _ q91
                                 have q93 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q20 _ q66 _ (@Tropic.Lin.radd q6 q20 q14 _ (Tropic.spot_intro q6 q20 10 q14 31 rfl rfl) q2 _ (Tropic.spot_intro q6 q20 11 q2 31 rfl rfl) _ _ q41
                                   (@Tropic.Op.negRow q6 q2))) _ q92
                                 have q121 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q20 _ q48) _ (@Tropic.Lin.rzPlus q6 q20 _ q28 _ (@Tropic.Lin.radd q6 q20 q14 _ (Tropic.spot_intro q6 q20 10 q14 31 rfl rfl) q2 _
                                   (Tropic.spot_intro q6 q20 11 q2 31 rfl rfl) _ _ q41 (@Tropic.Op.negRow q6 q2)))
                                 have q122 := Tropic.Lin.ofZero _ _ false q8 _ (Tropic.Lin.rzPlus _ _ _ q121 _ q92)
                                 have q138 := Tropic.Lin.ofGood _ _ true q17 false _ _ (Tropic.spot_intro q6 q20 2 q15 31 rfl rfl) (Tropic.Op.maxY q6 q2 q14)
                                 have q171 := Tropic.Lin.ofGood _ _ true q15 false _ _ (Tropic.spot_intro q6 q20 7 q17 31 rfl rfl) (Tropic.Op.maxX q6 x q16)
                                 have q172 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q20 _ q15 _ (Tropic.Lin.rzPlus _ _ _ q30 _ q33)) (Tropic.Pack.spot (Nat.pow 31 7)) q171
                                 have q185 := Tropic.checked q6 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 31 2)))))) 31 rfl rfl
                                 have q187 := fun (q1 : ¬AlmostEq (v G) |x| q3) => have q11 := (fun (q10 : ¬Tropic.Cmp q6 (v G) (Tropic.Step.one q6) q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q10) :); have q13 := (Tropic.Step.cmp_link _ _ _ _
                                   (Classical.byContradiction q11) (Tropic.Step.cmp_z _ _ _ _ q12) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q6 q20 1 q8 31 rfl rfl) (Classical.byContradiction q11)
                                   (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.rootMark q6 (v G)) :); have q26 := (fun (q4 : Tropic.Cmp q6 q7 q8 q9) => have q23 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 1 q8 31 rfl rfl) _ _
                                   (Tropic.spot_intro q6 q20 0 q9 31 rfl rfl) q4 q13 (Tropic.Mag.twoMark q6 (v G)) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 0 q9 31 rfl rfl) _ _ q21 q12
                                   (Tropic.Step.cmp_link _ _ _ _ q4 q13) _ (Tropic.Mag.plus _ _ _ _ q22 _ q23) q24 :); (Tropic.Mag.finish _ _ q25 :) :); have q74 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                   (Tropic.spot_intro q6 q20 0 q9 31 rfl rfl) q26 :); have q106 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q20 0 q9 31 rfl rfl) q26 :); have q114 := (fun
                                   (q35 : ¬Tropic.Good q6 false false q18) => have q55 := (fun (q54 : ¬Tropic.Good q6 false false q17) => q35 (Tropic.Op.maxComp q6 x q16 q54) :); have q56 := (Tropic.Step.of_zero _ _ true
                                   (Classical.byContradiction q55) :); have q57 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q6 q20 7 q17 31 rfl rfl) q56 :); have q61 := (fun (q59 : Tropic.Good q6 true true q18) =>
                                   have q60 := (Tropic.Step.sign_zero _ q18 (Tropic.Op.maxY q6 x q16) q59 :); (q35 q60 :) :); have q63 := (fun (q47 : ¬Tropic.Promo q6 true q18 x) => have q52 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                   (Tropic.spot_intro q6 q20 5 x 31 rfl rfl) q47 :); have q53 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) q52 2 :); have q58 := (Tropic.Lin.plus _ _ _ _ _ q53
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) q57 :); (Tropic.Lin.finish q6 q20 true q18 true (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.spot_intro q6 q20 9 q18 31 rfl rfl) (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Pack.swap
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))))) (Tropic.Pack.spot (Nat.pow 31 6)))
                                   (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q58) 0
                                   (@Tropic.checked q6 q20 _ 31 rfl rfl) q61 :) :); have q64 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q63) :); have q71 := (Tropic.Lin.ofGood _ _ false q8 true _ _
                                   (Tropic.spot_intro q6 q20 7 q17 31 rfl rfl) (Classical.byContradiction q55) :); have q72 := (Tropic.Lin.plus _ _ _ _ _ q70 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) q71 :); have q77 := (fun
                                   (q65 : Tropic.Good q6 false false q19) => have q73 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q6 q20 12 q19 31 rfl rfl) q65 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                   (Nat.pow 31 12)) q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q74 :); (Tropic.Lin.finish q6 q20 false q8 true (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.spot_intro q6 q20 1 q8 31 rfl rfl)
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 31 13)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 31 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 31 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))))) (Tropic.Lin.plus _ _ _ _ _ q72 _ q75) 0
                                   (@Tropic.checked q6 q20 _ 31 rfl rfl) q13 :) :); have q79 := (fun (q46 : Tropic.Cmp q6 q7 x q15) => Tropic.Step.cmp_link _ _ _ _ q46 (Tropic.Step.cmp_link _ q7 _ _ q64 q35)
                                   (Tropic.Op.maxComp q6 q2 q14 q77) :); have q80 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q20 2 q15 31 rfl rfl) q79 :); have q85 := (Tropic.Step.promo_sign _ _ _ _
                                   (Classical.byContradiction q63) :); have q87 := (fun (q36 : ¬Tropic.Promo q6 true x q9) => have q81 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q20 0 q9 31 rfl rfl) q36 :);
                                   have q82 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q81 2 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) q80 _ q82 :);
                                   have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 12)) q45 _ q83 :); (Tropic.Lin.finish q6 q20 true x true (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.spot_intro q6 q20 5 x 31 rfl rfl)
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 11)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 31 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 31 13)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) 2)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.times
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q84) 1 (@Tropic.checked q6 q20 _ 31 rfl rfl) q85 :) :); have q88 := (Tropic.Step.promo_cmp _ _ _ _
                                   (Classical.byContradiction q87) :); have q89 := (Tropic.Step.cmp_link _ q7 _ _ q88 (Tropic.Step.cmp_link _ q7 _ _ q64 q35) :); have q100 := (fun (q98 : Tropic.Cmp q6 q7 q8 q17) =>
                                   Tropic.Step.cmp_link _ _ _ _ q98 q13 (Classical.byContradiction q55) :); have q101 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q20 7 q17 31 rfl rfl) q100 :); have q104 := (fun
                                   (q102 : Tropic.Cmp q6 q7 q8 q15) => Tropic.Step.cmp_link _ _ _ _ q102 q13 (Tropic.Op.maxComp q6 q2 q14 q77) :); have q105 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                   (Tropic.spot_intro q6 q20 2 q15 31 rfl rfl) q104 :); have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 2)) q105 (Tropic.Pack.spot (Nat.pow 31 0)) q106 :);
                                   have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) q101 _ q107 :); have q110 := (fun (q90 : ¬Tropic.Cmp q6 q7 q8 x) =>
                                   have q94 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q20 5 x 31 rfl rfl) q90 :); have q95 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) q94 2 :);
                                   have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Lin.ofGood _ _ false q8 false _ _ q41 rfl) _ q95 :); have q97 := (Tropic.Lin.plus _ _ _ _ _
                                   (Tropic.Lin.ofZero _ _ false q8 _ q93) _ q96 :); (Tropic.Lin.finish q6 q20 false q8 true (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.spot_intro q6 q20 1 q8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6))
                                   (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2))
                                   (Tropic.Pack.spot (Nat.pow 31 0))))) (Tropic.Lin.plus _ _ _ _ _ q97 _ q108) 0 (@Tropic.checked q6 q20 _ 31 rfl rfl) q13 :) :); have q111 := (Tropic.Mag.weak _ _ _ _ _ _
                                   (Tropic.spot_intro q6 q20 1 q8 31 rfl rfl) _ _ (Tropic.spot_intro q6 q20 5 x 31 rfl rfl) (Classical.byContradiction q110) q13 (Tropic.Mag.rootMark q6 q7) :); have q112 := (Tropic.Mag.weak _ _ _ q7 _ _
                                   (Tropic.spot_intro q6 q20 5 x 31 rfl rfl) _ _ (Tropic.spot_intro q6 q20 0 q9 31 rfl rfl) q88 (Tropic.Step.cmp_link _ q7 _ _ q64 q35) (Tropic.Mag.rootMark q6 q7) :);
                                   have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 0 q9 31 rfl rfl) _ _ (Tropic.spot_intro q6 q20 1 q8 31 rfl rfl) q26 q89 _ (Tropic.Mag.plus _ _ _ _ q111 _ q112)
                                   (@Tropic.checked q6 q20 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q113 :) :); have q115 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q114) :); have q116 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _
                                   (Tropic.spot_intro q6 q20 9 q18 31 rfl rfl) q115 :); have q117 := (Tropic.Lin.plus _ _ _ _ _ q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q116 :);
                                   have q123 := (Tropic.Lin.ofGood _ _ false q8 true _ _ (Tropic.spot_intro q6 q20 9 q18 31 rfl rfl) (Classical.byContradiction q114) :); have q124 := (Tropic.Lin.plus _ _ _ _ _ q122 (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 31 9))) q123 :); have q128 := (fun (q120 : ¬Tropic.Good q6 false false q19) => have q125 := (Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q6 q20 2 q15 31 rfl rfl)
                                   (Tropic.Op.maxComp q6 q2 q14 q120) :); have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 2)) q125 (Tropic.Pack.spot (Nat.pow 31 0)) q106 :); (Tropic.Lin.finish q6 q20 false q8 true
                                   (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.spot_intro q6 q20 1 q8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot
                                   (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot
                                   (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.spot
                                   (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 11)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 0))))
                                   (Tropic.Lin.plus _ _ _ _ _ q124 _ q126) 0 (@Tropic.checked q6 q20 _ 31 rfl rfl) q13 :) :); have q129 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q6 q20 12 q19 31 rfl rfl)
                                   (Classical.byContradiction q128) :); have q130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 12)) q129 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q74 :); have q134 := (fun
                                   (q119 : Tropic.Good q6 false false q17) => have q131 := (Tropic.Lin.ofGood _ _ false q8 true _ _ (Tropic.spot_intro q6 q20 7 q17 31 rfl rfl) q119 :); have q132 := (Tropic.Lin.plus _ _ _ _ _ q70
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) q131 :); (Tropic.Lin.finish q6 q20 false q8 true (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.spot_intro q6 q20 1 q8 31 rfl rfl) (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 31 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))))))
                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))))
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 31 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))))) (Tropic.Lin.plus _ _ _ _ _ q132 _ q130) 0
                                   (@Tropic.checked q6 q20 _ 31 rfl rfl) q13 :) :); have q136 := (fun (q118 : Tropic.Cmp q6 q7 q17 q19) => Tropic.Step.cmp_link _ _ _ _ q118 q134 (Classical.byContradiction q128) :);
                                   have q137 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q20 12 q19 31 rfl rfl) q136 :); have q148 := (fun (q143 : Tropic.Good q6 true true q17) =>
                                   have q144 := (Tropic.Step.sign_zero _ q17 (Tropic.Op.maxX q6 x q16) q143 :); have q145 := (Tropic.Lin.ofGood _ _ false q8 true _ _ (Tropic.spot_intro q6 q20 7 q17 31 rfl rfl) q144 :);
                                   have q146 := (Tropic.Lin.plus _ _ _ _ _ q70 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) q145 :); (Tropic.Lin.finish q6 q20 false q8 true (Tropic.Pack.spot (Nat.pow 31 1))
                                   (Tropic.spot_intro q6 q20 1 q8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot
                                   (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 11)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.spot (Nat.pow 31 13)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 31 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))))
                                   (Tropic.Lin.plus _ _ _ _ _ q146 _ q130) 0 (@Tropic.checked q6 q20 _ 31 rfl rfl) q13 :) :); have q150 := (fun (q27 : ¬Tropic.Promo q6 false q17 q9) => have q139 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                   (Tropic.spot_intro q6 q20 0 q9 31 rfl rfl) q27 :); have q140 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 0)) q139 2 :); have q141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                   (Nat.pow 31 2)) q138 _ q140 :); have q142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) q137 _ q141 :); (Tropic.Lin.finish q6 q20 true q17 true (Tropic.Pack.spot
                                   (Nat.pow 31 7)) (Tropic.spot_intro q6 q20 7 q17 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot
                                   (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot
                                   (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 31 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 31 13))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 31 5))))) 2)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 31 2)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 0)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q117 _ q142) 0 (@Tropic.checked q6 q20 _ 31 rfl rfl) q148 :) :);
                                   have q151 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q150) :); have q155 := (fun (q153 : Tropic.Cmp q6 q7 q8 q18) => Tropic.Step.cmp_link _ _ _ _ q153 q13
                                   (Classical.byContradiction q114) :); have q156 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q20 9 q18 31 rfl rfl) q155 :); have q157 := (Tropic.Lin.plus _ _ _ _ _ q122
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q156 :); have q161 := (fun (q152 : ¬Tropic.Cmp q6 q7 q8 q15) => have q158 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                   (Tropic.spot_intro q6 q20 2 q15 31 rfl rfl) q152 :); have q159 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 2)) q158 (Tropic.Pack.spot (Nat.pow 31 0)) q106 :);
                                   (Tropic.Lin.finish q6 q20 false q8 true (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.spot_intro q6 q20 1 q8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Lin.plus _ _ _ _ _ q157 _ q159) 0 (@Tropic.checked q6 q20 _ 31 rfl rfl) q13 :) :); have q162 := (Tropic.Mag.weak _ _ _ _ _ _
                                   (Tropic.spot_intro q6 q20 1 q8 31 rfl rfl) _ _ (Tropic.spot_intro q6 q20 2 q15 31 rfl rfl) (Classical.byContradiction q161) q13 (Tropic.Mag.rootMark q6 q7) :);
                                   have q164 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q6 q20 9 q18 31 rfl rfl) q115 :); have q165 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q128) :);
                                   have q166 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q6 q20 12 q19 31 rfl rfl) q165 :); have q178 := (fun (q173 : Tropic.Good q6 true true q15) => have q174 := (Tropic.Step.sign_zero _ q15
                                   (Tropic.Op.maxY q6 q2 q14) q173 :); have q175 := (Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q6 q20 2 q15 31 rfl rfl) q174 :); have q176 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                   (Nat.pow 31 2)) q175 (Tropic.Pack.spot (Nat.pow 31 0)) q106 :); (Tropic.Lin.finish q6 q20 false q8 true (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.spot_intro q6 q20 1 q8 31 rfl rfl) (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 31 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))))) (Tropic.Pack.plus
                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))))) (Tropic.Pack.plus
                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.swap
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 31 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Lin.plus _ _ _ _ _ q124 _ q176) 0 (@Tropic.checked q6 q20 _ 31 rfl rfl) q13 :) :);
                                   have q180 := (fun (q163 : ¬Tropic.Cmp q6 q7 q15 q9) => have q167 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q20 0 q9 31 rfl rfl) q163 :); have q168 := (Tropic.Lin.times _ _ _ _
                                   (Tropic.Pack.spot (Nat.pow 31 0)) q167 2 :); have q169 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) q166 _ q168 :); have q170 := (Tropic.Lin.plus _ _ _ _
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q164 _ q169 :); (Tropic.Lin.finish q6 q20 true q15 true (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q6 q20 2 q15 31 rfl rfl) (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))))
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))))) (Tropic.Pack.times (Tropic.Pack.swap
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))) 2)))) (Tropic.Pack.spot (Nat.pow 31 7)))
                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 0)) 2))))
                                   (Tropic.Lin.plus _ _ _ _ _ q172 _ q170) 0 (@Tropic.checked q6 q20 _ 31 rfl rfl) q178 :) :); have q183 := (fun (q181 : Tropic.Good q6 false false q15) => Tropic.Lin.finish q6 q20 false q8 true
                                   (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.spot_intro q6 q20 1 q8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot
                                   (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot
                                   (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.spot
                                   (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 11)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 0))))
                                   (@Tropic.Lin.plus q6 q20 _ q8 _ q124 _ (@Tropic.Lin.plus q6 q20 _ q8 _ (@Tropic.Lin.ofGood q6 q20 _ q8 _ q15 _ (Tropic.spot_intro q6 q20 2 q15 31 rfl rfl) q181) _ q106)) 0
                                   (@Tropic.checked q6 q20 _ 31 rfl rfl) q13 :); have q184 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 2 q15 31 rfl rfl) _ _ (Tropic.spot_intro q6 q20 0 q9 31 rfl rfl)
                                   (Classical.byContradiction q180) q183 (Tropic.Mag.rootMark q6 q7) :); have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 0 q9 31 rfl rfl) _ _
                                   (Tropic.spot_intro q6 q20 1 q8 31 rfl rfl) q26 (Tropic.Step.cmp_link _ q7 _ _ q151 q134) _ (Tropic.Mag.plus _ _ _ _ q162 _ q184) q185 :); (Tropic.Mag.finish _ _ q186 :)
                                 exact Classical.byContradiction q187)

theorem res_mul (hx : G.Mod x) (hy : G.Mod y) :
    G.res (x*y) = G.res x * G.res y := by
  apply res_eq
  rw [R.val_mul]
  exact (res_approx hx).mul (res_approx hy) hx hy

theorem res_pow (hx : G.Mod x) (n : ℕ) :
    G.res (x^n) = G.res x ^ n := by
  apply res_eq
  rw [R.val_pow]
  exact (res_approx hx).pow hx n

-- Inversion works even for nonmoderate (junk maps to 0), but
-- most useful on nontiny.
theorem res_inv (hx : G.Mod x) (h : ¬ G.Tiny x) :
    G.res x⁻¹ = (G.res x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← res_mul (by (set_option backward.isDefEq.respectTransparency false in
                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                     let q5 := Tropic.Step.one q4
                     have q8 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => x⁻¹) fun h => x) }) 0 q5 9 rfl rfl
                     have q9 := Tropic.Mag.ofUnit _ _ (v G) _ (Tropic.Mag.ofOne _ _ _ q8)
                     have q10 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => x⁻¹) fun h => x) }) 2 x 9 rfl rfl
                     have q11 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => x⁻¹) fun h => x) }) 1 (x⁻¹) 9 rfl rfl
                     have q16 := fun (q14 : ¬Tropic.Cmp q4 (v G) q5 x) => @Iff.mp _ (¬¬Grow (v G) 1 x) (Iff.refl (¬Tiny G x)) h (@Iff.mpr _ _ (@Iff.refl _) q14)
                     have q19 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => x⁻¹) fun h => x) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot
                       (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))))) 9 rfl rfl
                     have q21 := fun (q1 : ¬Mod G x⁻¹) => have q7 := (fun (q2 : Tropic.Good q4 false false x) => have q6 := (Iff.mpr (Tropic.Step.inv_good q4 x (x⁻¹) rfl false false) q2 :); (Tropic.Step.cmp_z q4 (v G) (x⁻¹) q5 q1 q6 :) :);
                       have q12 := (Tropic.Mag.ofInv _ _ _ _ q10 _ _ q11 (@Eq.refl (Obj.El (fixed ℝ)) (x⁻¹)) q7 :); have q13 := (Tropic.Mag.ofUnit _ _ (v G) _ (Tropic.Mag.negUnit _ _ _ q12) :);
                       have q17 := (Tropic.Mag.weak _ _ _ _ _ _ q8 _ _ q10 (Classical.byContradiction q16) (Tropic.Step.cmp_link q4 (v G) x q5 hx q7) (Tropic.Mag.rootMark q4 (v G)) :); have q18 := (Tropic.Mag.plus _ _ _ _
                       (Tropic.Mag.times _ _ _ _ q9 2) _ (Tropic.Mag.plus _ _ _ _ q13 _ q17) :); have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q11 q1 (Tropic.Step.cmp_link q4 (v G) x q5 hx q7) _ q18 q19 :);
                       (Tropic.Mag.finish _ _ q20 :)
                     exact Classical.byContradiction q21)) hx, inv_mul_cancel₀ (by (set_option backward.isDefEq.respectTransparency false in
                                                                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                    let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                    let q5 := Tropic.Step.one q4
                                                                                    have q8 := fun (q6 : ¬Tropic.Cmp q4 (v G) q5 x) => @Iff.mp _ (¬¬Grow (v G) 1 x) (Iff.refl (¬Tiny G x)) h (@Iff.mpr _ _ (@Iff.refl _) q6)
                                                                                    have q14 := fun (q1 : ¬x ≠ 0) => have q10 := (fun (q9 : ¬Tropic.Good q4 false false x) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q12 := (fun
                                                                                      (q2 : ¬Tropic.Good q4 false false q5) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q8) q2 (Classical.byContradiction q10) :);
                                                                                      have q13 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q12) :); (Tropic.Step.pos_one _ q13 :)
                                                                                    exact Classical.byContradiction q14)), res_one]

theorem res_div (hx : G.Mod x) (hy : G.Mod y) (h : ¬ G.Tiny y) :
    G.res (x/y) = G.res x / G.res y := by
  rw [div_eq_mul_inv, div_eq_mul_inv, res_mul hx (by (set_option backward.isDefEq.respectTransparency false in
                                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                      let q5 := Tropic.Step.one q4
                                                      have q8 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => y⁻¹) fun h => y) }) 0 q5 9 rfl rfl
                                                      have q9 := Tropic.Mag.ofUnit _ _ (v G) _ (Tropic.Mag.ofOne _ _ _ q8)
                                                      have q10 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => y⁻¹) fun h => y) }) 2 y 9 rfl rfl
                                                      have q11 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => y⁻¹) fun h => y) }) 1 (y⁻¹) 9 rfl rfl
                                                      have q16 := fun (q14 : ¬Tropic.Cmp q4 (v G) q5 y) => @Iff.mp _ (¬¬Grow (v G) 1 y) (Iff.refl (¬Tiny G y)) h (@Iff.mpr _ _ (@Iff.refl _) q14)
                                                      have q19 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => y⁻¹) fun h => y) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 9 0))))))) 9 rfl rfl
                                                      have q21 := fun (q1 : ¬Mod G y⁻¹) => have q7 := (fun (q2 : Tropic.Good q4 false false y) => have q6 := (Iff.mpr (Tropic.Step.inv_good q4 y (y⁻¹) rfl false false) q2 :);
                                                        (Tropic.Step.cmp_z q4 (v G) (y⁻¹) q5 q1 q6 :) :); have q12 := (Tropic.Mag.ofInv _ _ _ _ q10 _ _ q11 (@Eq.refl (Obj.El (fixed ℝ)) (y⁻¹)) q7 :); have q13 := (Tropic.Mag.ofUnit _ _
                                                        (v G) _ (Tropic.Mag.negUnit _ _ _ q12) :); have q17 := (Tropic.Mag.weak _ _ _ _ _ _ q8 _ _ q10 (Classical.byContradiction q16) (Tropic.Step.cmp_link q4 (v G) y q5 hy q7)
                                                        (Tropic.Mag.rootMark q4 (v G)) :); have q18 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q9 2) _ (Tropic.Mag.plus _ _ _ _ q13 _ q17) :);
                                                        have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q11 q1 (Tropic.Step.cmp_link q4 (v G) y q5 hy q7) _ q18 q19 :); (Tropic.Mag.finish _ _ q20 :)
                                                      exact Classical.byContradiction q21)), res_inv hy h]

end Scale
end OAI.NumberTheory.RankCircuits.NSA
