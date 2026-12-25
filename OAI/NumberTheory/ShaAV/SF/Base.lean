-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Gauge.Tilt

/-!
## Scales for the finiteness proof

Adapted from and relying on `ShaFiniteness.Base`. Also see the credits in
`ShaFiniteness.lean`.

* A digit still ranges over r = X = 2^t values; h = log X.
* In dimension g the digit splits as g pieces with R = 2^i values each.
* On the other hand, we take P (the reference size for log p) **larger**
  relative to X, depending on g. We take the frequency scale f = X^60 / P,
  so Pf X^(-60) = 1 as in the earlier proof. This preserves the amount of
  slack in comparing fees to the gain for a switch.
  Meanwhile Pf^(1+1/g) stays under control.
* D, W, d are based on P as in the earlier proof. The torsion grid
  Γ ≃ (ℤ/Dℤ)^(2g) decomposes into more digits but still a number independent
  of the period.
* Y is a bucket for constants, allowed to grow very slowly, used for
  example in running a schedule made of copies of the digit decomposition.
* In the API `dim` denotes g; the name `g` denotes log|Γ| as before.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open Filter

def stepsAux (dim : ℕ) := (100 * (1 + dim) * Param.B) * (2 * dim)

structure ParamV where
  base : Param
  dim : ℕ
  Y : ℕ
  i : ℕ
  dim_pos : 0 < dim
  t_eq' : base.t = i * dim
  y_big : Real.exp 1e100 ≤ Y
  y_small : (Y : ℝ) ≤ (base.t : ℝ) ^ (1e-8 : ℝ)
  steps_bound : stepsAux dim ≤ Y

def largeV (dim : ℕ) : Filter ParamV :=
  comap ParamV.Y atTop ⊓ principal {u | u.dim = dim}

namespace ParamV
export Param (a A C B C0 r0 pow2Aux)

variable (u : ParamV)

abbrev t := u.base.t
abbrev r := u.base.r
abbrev X := u.base.X
abbrev h := u.base.h
abbrev L := u.base.L

lemma t_big : Real.exp 1e100 ≤ u.t := u.base.t_big
lemma t_eq : u.t = u.i * u.dim := u.t_eq'
lemma t_pos : 0 < u.t := u.base.t_pos
lemma r_eq : u.r = 2 ^ u.t := u.base.r_eq
lemma r_pos : 0 < u.r := u.base.r_pos
lemma X_pos : 0 < u.X := u.base.X_pos
lemma h_pos : 0 < u.h := u.base.h_pos
lemma L_pos : 0 < u.L := u.base.L_pos


lemma Y_pos : 0 < u.Y := by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                             have q3 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                               (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                               (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                             have q4 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q3
                             have q5 := HeckeWeil.Money.NormLemma.tr _ _ _ q4 (@HeckeWeil.Money.NormLemma.ti1' _)
                             have q6 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q5
                             have q7 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q6) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.Y))
                             have q8 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q7 (y_big u))
                             have q9 := HeckeWeil.Money.Translate.n_lt _ _ _ _ HeckeWeil.Money.Translate.nzero (HeckeWeil.Money.NormLemma.rr (Nat.cast u.Y))
                             have q11 := fun (q1 : ¬0 < u.Y) => have q10 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q9 q1) :); (HeckeWeil.Money.badPair _ _ q8 q10 :)
                             exact Classical.byContradiction q11)

instance : NeZero u.dim := ⟨u.dim_pos.ne'⟩
instance : NeZero u.Y := ⟨u.Y_pos.ne'⟩

def stride := 100 * (1 + u.dim) * B
def steps := u.stride * (2 * u.dim)

lemma stride_pos : 0 < u.stride := by unfold stride; (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 := 1 + u.dim
                                                      have q3 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast u.dim))
                                                      have q4 := HeckeWeil.Money.DB.addPN _ _ HeckeWeil.Money.DB.onePos q3
                                                      let q6 : ℝ := 1 + Nat.cast u.dim
                                                      have q10 := fun (q5 : HeckeWeil.Money.NormLemma.qp 19999999999 0 * q6 ≤ 0) => have q9 := (fun (q7 : 0 < q6) => HeckeWeil.Money.absurdLt _ _ (@HeckeWeil.Money.DB.Same.pos q6 _
                                                        (@HeckeWeil.Money.DB.scaleSame 19999999999 0 q6) q7) q5 :); (HeckeWeil.Money.refuteLt _ _ q9 :)
                                                      have q11 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.dim))
                                                      have q12 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.nadd 1 u.dim) q11
                                                      have q13 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 99) q12
                                                      have q14 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.nmul 100 q2) q13
                                                      have q15 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q14 (HeckeWeil.Money.NormLemma.qp_nat 199999999)
                                                      have q16 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 99 0) q6 (HeckeWeil.Money.NormLemma.qp 199999999 0)
                                                      have q17 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm q6 _))
                                                        (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass' _ _ q6) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q6 q6
                                                        (@HeckeWeil.Money.NormLemma.qp_mul 99 0 199999999 0 19999999999 0 rfl) (@HeckeWeil.Money.NormLemma.rr q6)))
                                                      have q18 := HeckeWeil.Money.NormLemma.tr _ _ _ q15 (HeckeWeil.Money.NormLemma.tr _ _ _ q16 q17)
                                                      have q19 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast (100 * q2) * Nat.cast 200000000) _ (HeckeWeil.Money.Translate.nmul (100 * q2) B) q18
                                                      have q20 := HeckeWeil.Money.Translate.n_lt _ _ _ _ HeckeWeil.Money.Translate.nzero q19
                                                      have q23 := fun (q1 : ¬0 < 100 * q2 * B) => have q21 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q20 q1) :);
                                                        (HeckeWeil.Money.badPair _ _ q4 (HeckeWeil.Money.protectCut _ q10 q21) :)
                                                      exact Classical.byContradiction q23)
lemma steps_pos : 0 < u.steps := mul_pos u.stride_pos (by have := u.dim_pos; omega)
lemma steps_bounds : 1 ≤ u.steps ∧ u.steps ≤ u.Y :=
  ⟨u.steps_pos, u.steps_bound⟩

lemma stride_bounds : 1 ≤ u.stride ∧ u.stride ≤ u.Y := by
  refine ⟨u.stride_pos, le_trans ?_ u.steps_bounds.2⟩
  unfold steps
  exact Nat.le_mul_of_pos_right _ (by have := u.dim_pos; omega)

lemma dim_bounds : 1 ≤ u.dim ∧ u.dim ≤ u.Y := by
  refine ⟨u.dim_pos, le_trans ?_ u.steps_bounds.2⟩
  unfold steps
  exact le_trans (by omega : u.dim ≤ 2 * u.dim) (Nat.le_mul_of_pos_left _ u.stride_pos)

instance : NeZero u.stride := ⟨u.stride_pos.ne'⟩
instance : NeZero u.steps := ⟨u.steps_pos.ne'⟩

def R : ℕ := pow2Aux u.i
lemma R_eq : u.R = 2 ^ u.i := (pow2Aux _).2
lemma R_pos : 0 < u.R := by rw [R_eq]; exact Nat.two_pow_pos _
instance : NeZero u.R := ⟨u.R_pos.ne'⟩

lemma r_eq' : u.r = u.R ^ u.dim := by rw [r_eq, R_eq, t_eq, pow_mul]

lemma h_eq : u.h = u.dim * Real.log u.R := by
  change Real.log (u.r : ℝ) = _
  rw [u.r_eq', Nat.cast_pow, Real.log_pow]

set_option maxHeartbeats 4000000 in
lemma R_bounds :
    u.L ^ (0.9 : ℝ) ≤ Real.log u.R ∧ u.R ≤ u.r ∧ 1 ≤ u.R := by
  refine ⟨?_, ?_, u.R_pos⟩
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := Real.log (Nat.cast (R u))
     have q3 := HeckeWeil.Money.payLeaf 0 5545599445440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have q4 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 554559944544 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q3
     have q5 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7999999200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971275795781250 (Real.log 1)) _ q4
     let q6 := Real.log q2
     let q7 := HeckeWeil.Money.scale 5545600000000 q6
     let q8 := Real.log (Nat.cast (Param.r u.base))
     let q9 := Real.log q8
     let q10 := q7 + HeckeWeil.Money.scale 5545600000000 q9
     let q11 := HeckeWeil.Money.NormLemma.qp 99 0 * q8
     let q12 := Real.log q11
     let q13 := HeckeWeil.Money.scale 4991040000000 q12
     let q14 := q11 ^ HeckeWeil.Money.NormLemma.qp 8 9
     let q15 := Real.log q14
     let q16 := HeckeWeil.Money.scale 5545600000000 q15
     let q17 := q13 + (HeckeWeil.Money.scale 4991040000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q16)
     let q18 := q10 + q17
     let q19 : ℝ := Nat.cast u.dim
     let q20 := q19 * q2
     let q21 := Real.log q20
     let q22 := HeckeWeil.Money.scale 5545600000000 q21
     let q23 := q22 + HeckeWeil.Money.scale 5545600000000 (Real.log q19)
     let q24 : ℝ := Nat.cast u.base.t
     let q25 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q24
     let q26 := Real.log q25
     let q27 := HeckeWeil.Money.scale 554560000000 q26
     let q28 := q23 + (HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966839315781250 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q27)
     let q29 := Real.log q24
     let q30 := HeckeWeil.Money.scale 554560000000 q29 + HeckeWeil.Money.scale 554559944544 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     let q31 := q24 ^ HeckeWeil.Money.NormLemma.qp 0 99999999
     let q32 := Real.log q31
     let q33 := HeckeWeil.Money.scale 5545600000000 q32
     let q34 := q33 + (HeckeWeil.Money.scale 4991040000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4991040000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
     let q35 := q28 + (q30 + q34)
     have q36 := HeckeWeil.Money.payLeft _ _ _ q35 _ (HeckeWeil.Money.payLeft _ _ _ q18 _ q5)
     let q37 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7999999200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971275795781250 (Real.log 1)) + q18
     let q38 := q37 + q35
     let q39 := HeckeWeil.Money.scale 5545599445440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7999999200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971275795781250 (Real.log 1)) + q18 + q35
     have q40 := HeckeWeil.Money.payScale 554559944544 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q38 q39 1 q36
     have q41 := HeckeWeil.Money.payLeaf 554559944544 554559944544 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q42 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q41
     have q43 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7999999200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971275795781250 (Real.log 1)) _ q42
     have q44 := HeckeWeil.Money.payLeft _ _ _ q35 _ (HeckeWeil.Money.payLeft _ _ _ q18 _ q43)
     have q45 := HeckeWeil.Money.payScale 554559944544 1 q38 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 1109119889088
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7999999200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971275795781250 (Real.log 1)) + q18 + q35)
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q44
     have q46 := HeckeWeil.Money.payLe _ _ _ _ _ _ q40 q45 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     have q47 := HeckeWeil.Money.payRight _ _ _ q28 _ (@HeckeWeil.Money.payLeft 554559944544 q30 _ q34 _ (@HeckeWeil.Money.payRight 554559944544 _ _ _ _ (@HeckeWeil.Money.payLeaf 554559944544 554559944544 _)))
     have q48 := HeckeWeil.Money.payLe _ _ _ _ _ _ q44 (HeckeWeil.Money.payRight _ _ _ q37 _ q47) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
     have q49 := HeckeWeil.Money.payLeaf 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966839315781250 4436480000000 (Real.log 1)
     have q50 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7999999200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q49
     have q51 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q50
     let q52 := HeckeWeil.Money.scale 554560000000 q29 + HeckeWeil.Money.scale 1109119889088 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     let q53 := q28 + (q52 + q34)
     have q54 := HeckeWeil.Money.payLeft _ _ _ q53 _ (HeckeWeil.Money.payLeft _ _ _ q18 _ q51)
     have q55 := HeckeWeil.Money.payLe _ _ _ _ _ _ q54 (@HeckeWeil.Money.payZero 4436480000000 _) (HeckeWeil.Money.weakenEq _ _ Real.log_one)
     have q56 := HeckeWeil.Money.payLeaf 0 4991040000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have q57 := HeckeWeil.Money.payRight _ _ _ q13 _ (HeckeWeil.Money.payLeft _ _ _ q16 _ q56)
     have q58 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7999999200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966839315781250 (Real.log 1))) _
       (HeckeWeil.Money.payRight _ _ _ q10 _ q57)
     have q59 := HeckeWeil.Money.payLeaf 4991040000000 4991040000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have q60 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4991040000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q59
     have q61 := HeckeWeil.Money.payRight _ _ _ q52 _ (HeckeWeil.Money.payRight _ _ _ q33 _ q60)
     let q62 := q10 + (q13 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q16))
     let q63 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7999999200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966839315781250 (Real.log 1)) + q62
     have q64 := HeckeWeil.Money.payRight _ _ _ q63 _ (HeckeWeil.Money.payRight _ _ _ q28 _ q61)
     let q65 := q33 + (HeckeWeil.Money.scale 9982080000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4991040000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
     let q66 := q28 + (q52 + q65)
     let q67 := q63 + q66
     have q68 := HeckeWeil.Money.payScale 4991040000000 1 (q63 + q53) q67 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q64
     have q69 := HeckeWeil.Money.payLeaf 4991040000000 4991040000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     have q70 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9982080000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q69
     have q71 := HeckeWeil.Money.payRight _ _ _ q52 _ (HeckeWeil.Money.payRight _ _ _ q33 _ q70)
     have q72 := HeckeWeil.Money.payRight _ _ _ q63 _ (HeckeWeil.Money.payRight _ _ _ q28 _ q71)
     have q73 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q53 _ q58) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q68 q72) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
     have q74 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q46 q48) (HeckeWeil.Money.stepLL _ _ _ q55 q73)
     have q75 := HeckeWeil.Money.payLeaf 7999999200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 9982080000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q76 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966839315781250 (Real.log 1)) _ q75
     have q77 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q76
     have q78 := HeckeWeil.Money.payLeft _ _ _ q66 _ (HeckeWeil.Money.payLeft _ _ _ q62 _ q77)
     have q79 := HeckeWeil.Money.payScale 4991040000000 2 q67 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7999999200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009982080000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966839315781250 (Real.log 1)) + q62 + q66) (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) q78
     have q80 := HeckeWeil.Money.payLeaf 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966839315781250 4991040000000 (Real.log 1)
     have q81 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7999999200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009982080000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q80
     have q82 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q81
     have q83 := HeckeWeil.Money.payLeft _ _ _ q66 _ (HeckeWeil.Money.payLeft _ _ _ q62 _ q82)
     have q84 := HeckeWeil.Money.payLe _ _ _ _ _ _ q72 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q79 q83) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
     have q85 := HeckeWeil.Money.payRight _ _ _ q28 _ (@HeckeWeil.Money.payRight 5545600000000 _ q65 q52 q32 (@HeckeWeil.Money.payLeft 5545600000000 _ q33 _ q32 (@HeckeWeil.Money.payLeaf 0 5545600000000 q32)))
     let q86 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7999999200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009982080000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971830355781250 (Real.log 1)) + q62
     let q87 := HeckeWeil.Money.scale 0 q32 + (HeckeWeil.Money.scale 9982080000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4991040000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
     let q88 := q86 + (q28 + (q52 + q87))
     have q89 := HeckeWeil.Money.payScale 55456 100000000 q88 (q86 + q66) q32 (HeckeWeil.Money.payRight _ _ _ q86 _ q85)
     have q90 := HeckeWeil.Money.payRight _ _ _ q28 _ (@HeckeWeil.Money.payLeft 55456 q52 _ q87 q29 (@HeckeWeil.Money.payLeft 55456 _ _ _ q29 (@HeckeWeil.Money.payLeaf 554560000000 55456 q29)))
     have q91 := HeckeWeil.Money.payScale 55456 1 q88 (q86 + (q28 + (HeckeWeil.Money.scale 554560055456 q29 + HeckeWeil.Money.scale 1109119889088 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q87))) q29 (HeckeWeil.Money.payRight _ _ _ q86 _ q90)
     have q92 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q24)
     have q93 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.rpQ _ 0 99999999 q92)
     have q94 := HeckeWeil.Money.stepLL _ _ _ q84 (HeckeWeil.Money.payLe _ _ _ _ _ _ q89 q91 q93)
     have q95 := HeckeWeil.Money.payLeaf 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966284755781250 554560000000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have q96 := HeckeWeil.Money.payRight _ _ _ q23 _ (HeckeWeil.Money.payLeft _ _ _ q27 _ q95)
     let q97 := HeckeWeil.Money.scale 55456 q29 + HeckeWeil.Money.scale 1109119889088 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q87
     have q98 := HeckeWeil.Money.payRight _ _ _ q86 _ (HeckeWeil.Money.payLeft _ _ _ q97 _ q96)
     have q99 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1109119889088 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 55456 554560000000 q29)
     have q100 := HeckeWeil.Money.payRight _ _ _ q28 _ (HeckeWeil.Money.payLeft _ _ _ q87 _ q99)
     have q101 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q98 (HeckeWeil.Money.payRight _ _ _ q86 _ q100)
     have q102 := HeckeWeil.Money.payLeaf 554560000000 554560000000 q26
     have q103 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966284755781250 (Real.log (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q102
     have q104 := HeckeWeil.Money.payLeft _ _ _ q97 _ (HeckeWeil.Money.payRight _ _ _ q23 _ q103)
     have q113 := fun (q105 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q106 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q108 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q105 :);
       have q109 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _
       (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q106 :); have q112 := (fun (q107 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q110 := (HeckeWeil.Money.stepTL _ _ _ q109
       (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q107) :); (HeckeWeil.Money.crash _
       (HeckeWeil.Money.stepTT _ _ _ q108 q110) :) :); (HeckeWeil.Money.refuteLe _ _ q112 :)
     have q114 := HeckeWeil.Money.protectCut _ q113 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have q115 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q116 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have q117 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q116
     have q118 := HeckeWeil.Money.NormLemma.tr _ _ _ q117 (@HeckeWeil.Money.NormLemma.ti1' _)
     have q119 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q118
     have q120 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q119) (HeckeWeil.Money.NormLemma.rr q24)
     have q121 := HeckeWeil.Money.Translate.yes _ _ q120 (Param.t_big u.base)
     have q122 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q121
     have q123 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q114 q122)
     have q124 := HeckeWeil.Money.payLe _ _ _ _ _ _ q101 (HeckeWeil.Money.payRight _ _ _ q86 _ q104) (HeckeWeil.Money.flipEq _ _ q123)
     have q125 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 5545600000000 q15)
     have q126 := HeckeWeil.Money.payRight _ _ _ q10 _ (HeckeWeil.Money.payRight _ _ _ q13 _ q125)
     have q127 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7999999200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009982080000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971830355781250 (Real.log 1))) _ q126
     let q128 := HeckeWeil.Money.scale 1109120000000 q26
     let q129 := HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966284755781250 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q128
     let q130 := q23 + q129 + q97
     let q131 := HeckeWeil.Money.scale 0 q15
     let q132 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q131
     let q133 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7999999200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009982080000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971830355781250 (Real.log 1)) + (q10 + (q13 + q132)) + q130
     have q134 := HeckeWeil.Money.payScale 554560000000 10 q133 (q86 + q130) q15 (HeckeWeil.Money.payLeft _ _ _ q130 _ q127)
     have q135 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7999999200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009982080000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971830355781250 (Real.log 1))) _
       (@HeckeWeil.Money.payRight 4991040000000 _ _ q10 q12 (@HeckeWeil.Money.payLeft 4991040000000 q13 _ q132 q12 (@HeckeWeil.Money.payLeaf 4991040000000 4991040000000 q12)))
     have q136 := HeckeWeil.Money.payScale 554560000000 9 q133 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7999999200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009982080000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971830355781250
       (Real.log 1)) + (q10 + (HeckeWeil.Money.scale 9982080000000 q12 + q132)) + q130) q12 (HeckeWeil.Money.payLeft _ _ _ q130 _ q135)
     let q139 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q24)
     let q143 := HeckeWeil.Money.scale 1 q20
     have q144 := HeckeWeil.Money.payLeft _ _ _ q143 _ (HeckeWeil.Money.payLeaf 0 1 q8)
     let q145 := HeckeWeil.Money.scale 1 q139
     let q146 := HeckeWeil.Money.scale 1 q25 + q145
     have q147 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q8) _ (HeckeWeil.Money.payLeaf 1 1 q20)
     have q149 := HeckeWeil.Money.payLeft _ _ _ q145 _ (HeckeWeil.Money.payLeaf 0 1 q25)
     let q150 := HeckeWeil.Money.scale 0 q8 + HeckeWeil.Money.scale 2 q20
     let q151 := HeckeWeil.Money.scale 0 q25
     have q152 := HeckeWeil.Money.payRight _ _ _ q151 _ (HeckeWeil.Money.payLeaf 1 1 q139)
     have q154 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q8) _ (HeckeWeil.Money.payLeaf 1 1 q20)
     let q155 := q151 + q145
     have q156 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 1 q8 + q143 + q155)
     have q162 := fun (q137 : 0 < q25) (q138 : q139 ≤ q8) (q140 : q139 = q25) (q141 : q8 = q20) => have q148 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q146 _ q144) (HeckeWeil.Money.payLeft _ _ _ q146 _ q147)
       (HeckeWeil.Money.weakenEq _ _ q141) :); have q153 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q150 _ q149) (HeckeWeil.Money.payRight _ _ _ q150 _ q152) (HeckeWeil.Money.flipEq _ _ q140) :);
       have q158 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q156 (@HeckeWeil.Money.payRight 1 q155 q146 _ q25 q149) q137 :); have q161 := (fun (q142 : q20 < 0) => have q157 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (HeckeWeil.Money.payLeft _ _ _ q155 _ q154) q156 q142 :); have q159 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q139 q8 (HeckeWeil.Money.payRight _ _ _ q150 _ q152) (@HeckeWeil.Money.payLeft 1 q150 _ _ q8
       (@HeckeWeil.Money.payLeft 1 _ _ _ q8 (HeckeWeil.Money.payLeaf 0 1 q8))) q138) (HeckeWeil.Money.stepTT _ _ _ q157 q158) :); have q160 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q148 q153) q159 :);
       (HeckeWeil.Money.crash _ q160 :) :); (HeckeWeil.Money.refuteLt _ _ q161 :)
     have q163 := HeckeWeil.Money.DB.rpPos _ q24 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q164 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
     have q165 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q24 q24
       (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q24)))
     have q166 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q164 q165) (Param.r_eq u.base)
     have q167 := HeckeWeil.Money.DB.logPosLe _ _ q163 (HeckeWeil.Money.flipEq _ _ q166)
     have q168 := HeckeWeil.Money.NormLemma.ticomm q24 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q169 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q170 := HeckeWeil.Money.protectCut _ q162 (HeckeWeil.Money.DB.mulPP _ _ q114 q122) q167 (HeckeWeil.Money.DB.rpLog _ _ _ q168 q169) (h_eq u)
     have q171 := HeckeWeil.Money.stepLL _ _ _ q170 (HeckeWeil.Money.flipEq q8 _ (h_eq u))
     have q172 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 99 0 q8) q171
     have q173 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.rpQ _ 8 9 q172)
     have q174 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7999999200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009982080000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971830355781250 (Real.log 1))) _
       (@HeckeWeil.Money.payRight 4991040000000 _ _ q10 _ (@HeckeWeil.Money.payRight 4991040000000 q132 _ q13 _ (@HeckeWeil.Money.payLeft 4991040000000 _ _ q131 _ q56)))
     let q175 := q13 + (HeckeWeil.Money.scale 4991040000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q131)
     have q176 := HeckeWeil.Money.payLeft _ _ _ q175 _ (@HeckeWeil.Money.payRight 4991040000000 _ _ q7 q9 (@HeckeWeil.Money.payLeaf 5545600000000 4991040000000 q9))
     have q177 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7999999200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009982080000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971830355781250 (Real.log 1))) _ q176
     have q178 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q130 _ q174) (HeckeWeil.Money.payLeft _ _ _ q130 _ q177)
     have q185 := fun (q179 : 0 < q14) (q180 : 0 < HeckeWeil.Money.NormLemma.qp 8 9) (q181 : 0 ≤ q11) => have q184 := (fun (q182 : q11 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.rpZeroPos _ _ q180 q181 q182) q179 :);
       (HeckeWeil.Money.refuteLe _ _ q184 :)
     have q191 := fun (q186 : 0 ≤ q20) (q187 : 0 < q19) => have q190 := (fun (q188 : q2 < 0) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPM _ _ q187 q188) q186 :); (HeckeWeil.Money.refuteLt _ _ q190 :)
     have q192 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr q19)
     have q193 := HeckeWeil.Money.Translate.yes _ _ q192 (And.left (dim_bounds u))
     have q194 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q193
     have q195 := HeckeWeil.Money.Translate.rdiv (Nat.cast 9) (10 ^ 1)
     have q196 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
     have q197 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
     have q198 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
     have q199 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q197 q198
     have q200 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q196 q199)
     have q201 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q200) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
     have q202 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 8) q201
     have q203 := HeckeWeil.Money.NormLemma.tr _ _ _ q202 (HeckeWeil.Money.NormLemma.qp_mul 8 0 0 9 8 9 rfl)
     have q204 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 9 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q195 q203)
     have q205 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q11 (@HeckeWeil.Money.NormLemma.co₂ _ q8 q8 _ _ (@HeckeWeil.Money.NormLemma.rr q8) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm q8 _)) q204
     have q206 := HeckeWeil.Money.Translate.r_le (@HPow.hPow ℝ ℝ ℝ _ (L u) (OfScientific.ofScientific 9 true 1)) _ _ _ q205 (HeckeWeil.Money.NormLemma.rr q2)
     have q214 := HeckeWeil.Money.payLeft _ _ _ q97 _ (@HeckeWeil.Money.payLeft 5545600000000 _ q23 q129 q21 (@HeckeWeil.Money.payLeft 5545600000000 _ q22 _ q21 (@HeckeWeil.Money.payLeaf 0 5545600000000 q21)))
     let q215 := HeckeWeil.Money.scale 10536640000000 q9
     let q216 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7999999200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009982080000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971830355781250 (Real.log 1)) + (q7 + q215 + q175)
     have q217 := HeckeWeil.Money.payLeaf 5545600000000 5545600000000 (Real.log q19)
     let q218 := HeckeWeil.Money.scale 0 q21
     have q219 := HeckeWeil.Money.payLeft _ _ _ q129 _ (HeckeWeil.Money.payRight _ _ _ q218 _ q217)
     have q220 := HeckeWeil.Money.payRight _ _ _ q216 _ (HeckeWeil.Money.payLeft _ _ _ q97 _ q219)
     have q221 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7999999200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009982080000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971830355781250 (Real.log 1))) _
       (@HeckeWeil.Money.payLeft 5545600000000 _ _ q175 q6 (@HeckeWeil.Money.payLeft 5545600000000 q7 _ q215 q6 (@HeckeWeil.Money.payLeaf 5545600000000 5545600000000 q6)))
     let q222 := HeckeWeil.Money.scale 11091200000000 (Real.log q19)
     let q223 := q218 + q222 + q129
     let q224 := q223 + q97
     have q225 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q220 (HeckeWeil.Money.payLeft _ _ _ q224 _ q221)
     have q230 := fun (q226 : 0 < q11) => have q229 := (fun (q227 : q8 ≤ 0) => have q228 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q8) q227 :); (HeckeWeil.Money.absurdLe _ _ q228 q226 :) :);
       (HeckeWeil.Money.refuteLe _ _ q229 :)
     have q234 := HeckeWeil.Money.payLeaf 9982080000000 7999999200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q235 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971830355781250 (Real.log 1)) _ q234
     have q236 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q235
     let q237 := HeckeWeil.Money.scale 11091200000000 q6
     let q238 := q237 + q215 + q175
     have q239 := HeckeWeil.Money.payLeft _ _ _ q224 _ (HeckeWeil.Money.payLeft _ _ _ q238 _ q236)
     let q240 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 9982080000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971830355781250 (Real.log 1)) + q238 + q224
     have q241 := HeckeWeil.Money.payScale 799999920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q240 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7999999200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009982080000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971830355781250 (Real.log 1)) + q238 + q224) (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) q239
     let q242 := HeckeWeil.Money.scale 5545599445440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 9982080000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971830355781250 (Real.log 1)) + q238
     have q243 := HeckeWeil.Money.payScale 799999920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q240 (q242 + q224) 1
       (@HeckeWeil.Money.payLeft 5545599445440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q224 _
       (@HeckeWeil.Money.payLeft 5545599445440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q238 _
       (@HeckeWeil.Money.payLeft 5545599445440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ _ _ q4)))
     have q244 := HeckeWeil.Money.payLt _ _ _ _ _ _ q241 q243 HeckeWeil.Money.LogConst.upper
     have q245 := HeckeWeil.Money.payLeaf 554559944544 554559944544 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q246 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 55456 q29) _ q245
     have q247 := HeckeWeil.Money.payRight _ _ _ q223 _ (HeckeWeil.Money.payLeft _ _ _ q87 _ q246)
     have q248 := HeckeWeil.Money.payRight _ _ _ q223 _ (@HeckeWeil.Money.payLeft 554559944544 _ q30 q87 q29 (@HeckeWeil.Money.payLeft 554559944544 _ _ _ q29 (@HeckeWeil.Money.payLeaf 55456 554559944544 q29)))
     have q249 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q242 _ q247) (HeckeWeil.Money.payRight _ _ _ q242 _ q248) (@HeckeWeil.Money.DB.logPosLe _ q24 (@Real.exp_pos _) q121)
     have q250 := HeckeWeil.Money.payLeaf 4991040000000 5545600000000 q9
     have q251 := HeckeWeil.Money.payLeft _ _ _ q175 _ (HeckeWeil.Money.payRight _ _ _ q237 _ q250)
     have q252 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5545599445440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 9982080000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971830355781250 (Real.log 1))) _ q251
     let q253 := q30 + q87
     have q254 := HeckeWeil.Money.payLeft _ _ _ (q223 + q253) _ q252
     have q255 := HeckeWeil.Money.payLeft _ _ _ q222 _ (HeckeWeil.Money.payLeaf 0 5545600000000 q21)
     let q256 := q22 + q222
     have q257 := HeckeWeil.Money.payLeft 5545600000000 (q218 + q222) q256 q129 q21 q255
     let q258 := HeckeWeil.Money.scale 4991040000000 q9
     have q259 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5545599445440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 9982080000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971830355781250 (Real.log 1)) + (q237 + q258 + q175)) _
       (HeckeWeil.Money.payLeft _ _ _ q253 _ q257)
     have q261 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5545599445440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 9982080000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971830355781250 (Real.log 1))) _
       (@HeckeWeil.Money.payLeft 5545600000000 _ _ q175 q6 (@HeckeWeil.Money.payLeft 5545600000000 q7 q237 q258 q6 (@HeckeWeil.Money.payLeaf 5545600000000 5545600000000 q6)))
     let q262 := q256 + q129 + q253
     have q263 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4991040000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 5545600000000 q15)
     let q264 := q7 + q258
     have q265 := HeckeWeil.Money.payRight _ _ _ q264 _ (HeckeWeil.Money.payRight _ _ _ q13 _ q263)
     have q266 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5545599445440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 9982080000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971830355781250 (Real.log 1))) _ q265
     have q272 := fun (q267 : 0 < q20) (q268 : 0 ≤ q19) => have q271 := (fun (q269 : q2 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q268 q269) q267 :); (HeckeWeil.Money.refuteLe _ _ q271 :)
     have q273 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q19)
     have q278 := HeckeWeil.Money.payLeft _ _ _ q253 _ (@HeckeWeil.Money.payRight 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966284755781250 _ q129 q256 _
       (@HeckeWeil.Money.payLeft 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966284755781250 _ _ q128 _
       (@HeckeWeil.Money.payLeaf 0 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966284755781250 _)))
     let q279 := q264 + q17
     have q280 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5545599445440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 9982080000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971830355781250 (Real.log 1)) + q279) _ q278
     have q281 := HeckeWeil.Money.payLeaf 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971830355781250 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966284755781250
       (Real.log 1)
     have q282 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9982080000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q281
     have q283 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5545599445440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q282
     have q284 := HeckeWeil.Money.payLeft _ _ _ (q256 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q128) + q253) _ (HeckeWeil.Money.payLeft _ _ _ q279 _ q283)
     have q285 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q294 := fun (q286 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q287 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q289 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
       (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q286 :);
       have q290 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _
       (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q287 :); have q293 := (fun (q288 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q291 := (HeckeWeil.Money.stepTL _ _ _ q290
       (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q288) :);
       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q289 q291) :) :); (HeckeWeil.Money.refuteLe _ _ q293 :)
     have q295 := HeckeWeil.Money.protectCut _ q294 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have q296 := HeckeWeil.Money.Bridge.cmpLt _ _ _ q285 _ _ _ (HeckeWeil.Money.Bridge.right 1) q114 q295
     have q297 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q102
     have q298 := HeckeWeil.Money.payLeft _ _ _ q253 _ (HeckeWeil.Money.payRight _ _ _ q256 _ q297)
     have q299 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5545599445440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 9982080000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 15999998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999938115111562500 (Real.log 1)) + q279) _ q298
     have q300 := HeckeWeil.Money.payLeft _ _ _ q17 _ (@HeckeWeil.Money.payRight 554560000000 q258 _ q7 q9 (@HeckeWeil.Money.payLeaf 4991040000000 554560000000 q9))
     have q301 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5545599445440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 9982080000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 15999998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999938115111562500 (Real.log 1))) _ q300
     let q302 := q256 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q27) + q253
     have q309 := fun (q303 : q139 = q25) (q304 : q139 ≤ q8) => have q308 := (fun (q305 : q8 < q25) => have q306 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q139 q8 (@HeckeWeil.Money.payRight 1 q155 _ _ q139 q152)
       (@HeckeWeil.Money.payLeft 1 _ _ q155 q8 (@HeckeWeil.Money.payLeaf 1 1 q8)) q304) (@HeckeWeil.Money.payLt 0 _ _ _ q8 q25 (@HeckeWeil.Money.payLeft 1 _ _ q155 q8 (@HeckeWeil.Money.payLeaf 1 1 q8))
       (@HeckeWeil.Money.payRight 1 q155 q146 _ q25 q149) q305) :); have q307 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q25 q139 (@HeckeWeil.Money.payRight 1 q155 q146 _ q25 q149)
       (@HeckeWeil.Money.payRight 1 q155 _ _ q139 q152) (@HeckeWeil.Money.flipEq q139 q25 q303)) q306 :); (HeckeWeil.Money.crash _ q307 :) :); (HeckeWeil.Money.refuteLt _ _ q308 :)
     have q310 := HeckeWeil.Money.protectCut _ q309 (HeckeWeil.Money.DB.rpLog _ _ _ q168 q169) q167
     have q311 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q25) _ _ _ (HeckeWeil.Money.Bridge.right q8) (HeckeWeil.Money.DB.mulPP _ _ q114 q122) q310
     have q312 := HeckeWeil.Money.payLe _ _ _ _ _ _ q299 (HeckeWeil.Money.payLeft _ _ _ q302 _ q301) q311
     have q313 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q280 q284 q296) q312
     have q314 := HeckeWeil.Money.payLeaf 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971275795781250 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966839315781250
       (Real.log 1)
     have q315 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9982080000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q314
     have q316 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5545599445440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q315
     have q317 := HeckeWeil.Money.payLeft _ _ _ q302 _ (HeckeWeil.Money.payLeft _ _ _ q18 _ q316)
     have q318 := HeckeWeil.Money.payLeaf 9982080000000 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966839315781250 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q319 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971275795781250 (Real.log 1)) _ q318
     have q320 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5545599445440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q319
     have q321 := HeckeWeil.Money.payLeft _ _ _ q302 _ (HeckeWeil.Money.payLeft _ _ _ q18 _ q320)
     let q322 := HeckeWeil.Money.scale 5545599445440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999976821395781250
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971275795781250 (Real.log 1)) + q18
     have q323 := HeckeWeil.Money.payScale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966839315781250 1
       (HeckeWeil.Money.scale 5545599445440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 9982080000000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971275795781250 (Real.log 1)) + q18 + q302) (q322 + q302) (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) q321
     have q324 := HeckeWeil.Money.payLeaf 0 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966839315781250 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have q325 := HeckeWeil.Money.payRight _ _ _ q256 _ (HeckeWeil.Money.payLeft _ _ _ q27 _ q324)
     have q326 := HeckeWeil.Money.payRight _ _ _ q322 _ (HeckeWeil.Money.payLeft _ _ _ q253 _ q325)
     have q332 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
     have q336 := fun (q327 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q328 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q330 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q327 :);
       have q331 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _
       (@HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13385692 _))) q328 :); have q335 := (fun (q329 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
       have q333 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q332 q329 :);
       have q334 := (HeckeWeil.Money.stepTT _ _ _ q330 (HeckeWeil.Money.stepTL _ _ _ q331 q333) :); (HeckeWeil.Money.crash _ q334 :) :); (HeckeWeil.Money.refuteLe _ _ q335 :)
     have q337 := HeckeWeil.Money.protectCut _ q336 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have q338 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q285 1) HeckeWeil.Money.DB.onePos q337
     have q339 := HeckeWeil.Money.payLt _ _ _ _ _ _ q317 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q323 q326) q338
     have q340 := HeckeWeil.Money.payRight _ _ _ q322 _ (@HeckeWeil.Money.payLeft 5545600000000 q28 _ q253 _ (@HeckeWeil.Money.payLeft 5545600000000 q23 q256 _ _ (@HeckeWeil.Money.payRight 5545600000000 _ q222 q22 _ q217)))
     have q341 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 9982080000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 4991040000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _
       (HeckeWeil.Money.payLeaf 0 5545600000000 q32)
     have q342 := HeckeWeil.Money.payRight _ _ _ q28 _ (HeckeWeil.Money.payRight _ _ _ q30 _ q341)
     let q344 : ℝ := Nat.cast u.Y
     have q347 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q31) _ (HeckeWeil.Money.payLeaf 0 1 q344)
     have q348 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q19) _ q347
     have q349 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q344) _ (HeckeWeil.Money.payLeaf 1 1 q31)
     have q350 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q19) _ q349
     have q354 := fun (q343 : q344 ≤ q31) (q345 : q19 ≤ q344) => have q353 := (fun (q346 : q31 < q19) => have q351 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ q31 q19 q350 (@HeckeWeil.Money.payLeft 1 _ _ _ q19
       (@HeckeWeil.Money.payLeaf 1 1 q19)) q346) (@HeckeWeil.Money.payLe 1 _ _ _ q19 q344 (@HeckeWeil.Money.payLeft 1 _ _ _ q19 (@HeckeWeil.Money.payLeaf 1 1 q19)) q348 q345) :); have q352 := (HeckeWeil.Money.stepLT _ _ _
       (HeckeWeil.Money.payLe _ _ _ _ _ _ q348 q350 q343) q351 :); (HeckeWeil.Money.crash _ q352 :) :); (HeckeWeil.Money.refuteLt _ _ q353 :)
     have q355 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 8)
     have q356 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 7)
     have q357 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 7
     have q358 := HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
     have q359 := HeckeWeil.Money.NormLemma.tr _ _ _ q356 (HeckeWeil.Money.NormLemma.tr _ _ _ q357 q358)
     have q360 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 8) q359
     have q361 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q360) (HeckeWeil.Money.NormLemma.qp_inv 99999999 0)
     have q362 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q361
     have q363 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 99999999)
     have q364 := HeckeWeil.Money.NormLemma.tr _ _ _ q355 (HeckeWeil.Money.NormLemma.tr _ _ _ q362 q363)
     have q365 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 8) q364
     have q366 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q24) q365
     have q367 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q344) q366
     have q368 := HeckeWeil.Money.Translate.yes _ _ q367 (y_small u)
     have q369 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q19) (HeckeWeil.Money.NormLemma.rr q344)
     have q370 := HeckeWeil.Money.Translate.yes _ _ q369 (And.right (dim_bounds u))
     have q371 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q19) _ _ _ (HeckeWeil.Money.Bridge.right q31) q194 (HeckeWeil.Money.protectCut _ q354 q368 q370)
     have q372 := HeckeWeil.Money.payLe _ _ _ _ _ _ q340 (HeckeWeil.Money.payRight _ _ _ q322 _ q342) q371
     let q373 := q322 + q35
     have q374 := HeckeWeil.Money.payScale 1218515625 4096 q373 (q322 + (q28 + (q30 + q65))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (@HeckeWeil.Money.payRight 4991040000000 q35 _ q322 _
       (@HeckeWeil.Money.payRight 4991040000000 _ _ q28 _ (@HeckeWeil.Money.payRight 4991040000000 q34 q65 q30 _ (HeckeWeil.Money.payRight _ _ _ q33 _ q60))))
     have q375 := HeckeWeil.Money.payLeaf 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999976821395781250 23178604218750 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q376 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7999999199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971275795781250 (Real.log 1)) _ q375
     have q377 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5545599445440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 554559944544
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q376
     have q378 := HeckeWeil.Money.payLeft _ _ _ q35 _ (HeckeWeil.Money.payLeft _ _ _ q18 _ q377)
     have q379 := HeckeWeil.Money.payScale 1218515625 19022 q373 q39 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q378
     have q380 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
     have q381 := HeckeWeil.Money.stepLL _ _ _ q372 (HeckeWeil.Money.payLe _ _ _ _ _ _ q374 q379 q380)
     have q382 := HeckeWeil.Money.stepTT _ _ _ q313 (HeckeWeil.Money.stepTL _ _ _ q339 q381)
     have q384 := fun (q1 : @Not (@LE.le ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (L u) (OfScientific.ofScientific 9 true 1)) q2)) => have q207 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q206 q1) :);
       have q208 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.protectCut _ q191 q170 q194) q207 :); have q209 := (HeckeWeil.Money.protectCut _ q185 q208 (HeckeWeil.Money.NormLemma.qp_pos 8 9) q172 :);
       have q210 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q209) :); have q211 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q130 _ q135) q178 q210 :); have q212 := (HeckeWeil.Money.stepLL _ _ _
       (HeckeWeil.Money.payLe _ _ _ _ _ _ q134 q136 q173) q211 :); have q213 := (HeckeWeil.Money.stepLL _ _ _ q94 (HeckeWeil.Money.stepLL _ _ _ q124 q212) :); have q231 := (HeckeWeil.Money.stepTL _ _ _
       (HeckeWeil.Money.protectCut _ q230 q209) (HeckeWeil.Money.weakenEq q8 _ (h_eq u)) :); have q232 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q231) :); have q233 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ q216 _ q214) q225 q232 :); have q260 := (HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.protectCut _ q230 q209) (HeckeWeil.Money.weakenEq q8 _ (h_eq u)) :);
       have q274 := (HeckeWeil.Money.DB.logPosLt _ _ (HeckeWeil.Money.protectCut _ q272 q231 q273) q207 :); have q275 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q262 _ q261)
       (HeckeWeil.Money.payLeft _ _ _ q262 _ q266) q274 :); have q276 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q254 q259 q260) q275 :); have q277 := (HeckeWeil.Money.stepTT _ _ _
       (HeckeWeil.Money.stepLT _ _ _ q233 q244) (HeckeWeil.Money.stepLT _ _ _ q249 q276) :); have q383 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q74 q213) (HeckeWeil.Money.stepTT _ _ _ q277 q382) :);
       (HeckeWeil.Money.crash _ q383 :)
     exact Classical.byContradiction q384)
  rw [u.r_eq']
  exact Nat.le_self_pow u.dim_pos.ne' _

def big : Param where
  t := u.t * (1 + u.dim)
  t_big := le_trans u.t_big (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (by omega)))

def P : ℝ := u.big.P
lemma P_pos : 0 < u.P := u.big.P_pos
lemma big_r : u.big.r = u.r ^ (1 + u.dim) := by
  rw [Param.r_eq, u.r_eq, ← pow_mul]; rfl
lemma big_X : u.big.X = u.X ^ (1 + u.dim) := by
  rw [Param.X, u.big_r, Nat.cast_pow]; rfl
lemma P_eq : u.P = u.X ^ (100 * (1 + u.dim)) := by
  rw [P, Param.P, u.big_X, ← pow_mul, Nat.mul_comm]
lemma logP_eq : Real.log u.P = (1 + u.dim : ℝ) * u.L := by
  rw [u.P_eq, Real.log_pow]
  change _ = _ * (Real.log u.X * 100)
  push_cast
  ring

lemma P_bounds :
    u.X ^ 100 ≤ u.P ∧ Real.log u.P ≤ u.L ^ (1.000001 : ℝ) := by
  constructor
  · rw [u.P_eq]
    exact pow_le_pow_right₀ (by (set_option backward.isDefEq.respectTransparency false in
                                 have q3 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                 have q4 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.base.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                 have q5 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                   (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr _)))
                                 have q6 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q3 q5) (Param.r_eq u.base)
                                 have q7 := HeckeWeil.Money.stepTL _ _ _ q4 (HeckeWeil.Money.flipEq _ _ q6)
                                 have q8 := HeckeWeil.Money.Translate.unitP _ (HeckeWeil.Money.Translate.nWhole _ _ q3) q7
                                 have q9 := fun (q1 : ¬1 ≤ X u) => have q2 := (HeckeWeil.Money.refuteLe _ (Nat.cast (Param.r u.base)) q1 :); (HeckeWeil.Money.badPair _ _ q2 q8 :)
                                 exact Classical.byContradiction q9)) (Nat.le_mul_of_pos_right _ (by omega))
  rw [u.logP_eq]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast u.dim
   let q3 := 1 + q2
   let q4 := q3 * L u
   let q5 := Real.log (Nat.cast (Param.r u.base))
   have q6 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q12 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
   have q16 := fun (q7 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q8 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q10 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q7 :); have q11 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30715692 _))) q8 :); have q15 := (fun (q9 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q13 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q12 q9 :); have q14 := (HeckeWeil.Money.stepTT _ _ _ q10 (HeckeWeil.Money.stepTT _ _ _ q11 q13) :);
     (HeckeWeil.Money.crash _ q14 :) :); (HeckeWeil.Money.refuteLt _ _ q15 :)
   have q17 := HeckeWeil.Money.protectCut _ q16 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q18 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q6 2) HeckeWeil.Money.DB.onePos q17
   have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q20 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q21 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q20
   have q22 := HeckeWeil.Money.NormLemma.tr _ _ _ q21 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q23 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q22
   let q24 : ℝ := Nat.cast u.base.t
   have q25 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q23) (HeckeWeil.Money.NormLemma.rr q24)
   have q26 := HeckeWeil.Money.Translate.yes _ _ q25 (Param.t_big u.base)
   have q27 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q26
   let q29 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q24)
   let q30 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q24
   have q33 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q29) _ (HeckeWeil.Money.payLeaf 0 1 q30)
   let q34 := HeckeWeil.Money.scale 1 q5
   have q35 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q30) _ (HeckeWeil.Money.payLeaf 1 1 q29)
   have q40 := fun (q28 : q29 = q30) (q31 : q29 ≤ q5) => have q36 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q34 _ q33) (HeckeWeil.Money.payRight _ _ _ q34 _ q35) (HeckeWeil.Money.flipEq _ _ q28) :);
     have q39 := (fun (q32 : q5 < q30) => have q37 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q29 q5 (HeckeWeil.Money.payRight _ _ _ q34 _ q35) (@HeckeWeil.Money.payLeft 1 q34 _ _ q5
     (@HeckeWeil.Money.payLeaf 1 1 q5)) q31) (@HeckeWeil.Money.payLt 0 _ _ _ q5 q30 (@HeckeWeil.Money.payLeft 1 q34 _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5)) (HeckeWeil.Money.payRight _ _ _ q34 _ q33) q32) :); (HeckeWeil.Money.crash _
     (HeckeWeil.Money.stepLT _ _ _ q36 q37) :) :); (HeckeWeil.Money.refuteLt _ _ q39 :)
   have q41 := HeckeWeil.Money.NormLemma.ticomm q24 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q42 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q43 := HeckeWeil.Money.DB.rpPos _ q24 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q44 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
   have q45 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q24 q24
     (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q24)))
   have q46 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q44 q45) (Param.r_eq u.base)
   have q47 := HeckeWeil.Money.DB.logPosLe _ _ q43 (HeckeWeil.Money.flipEq _ _ q46)
   have q48 := HeckeWeil.Money.protectCut _ q40 (HeckeWeil.Money.DB.rpLog _ _ _ q41 q42) q47
   have q49 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right q5) (HeckeWeil.Money.DB.mulPP _ _ q18 q27) q48
   let q51 := HeckeWeil.Money.NormLemma.qp 99 0 * q5
   have q55 := fun (q50 : q51 ≤ 0) => have q54 := (fun (q52 : 0 < q5) => have q53 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q5) q52 :); (HeckeWeil.Money.absurdLt _ _ q53 q50 :) :);
     (HeckeWeil.Money.refuteLt _ _ q54 :)
   let q59 := Real.log q3
   let q60 := q24 ^ HeckeWeil.Money.NormLemma.qp 0 99999999
   let q61 := Real.log q60
   let q67 := Real.log q24
   let q76 := q51 ^ HeckeWeil.Money.NormLemma.qp 1000000 999999
   let q77 := q5 * q3
   let q78 := HeckeWeil.Money.NormLemma.qp 99 0 * q77
   have q82 := HeckeWeil.Money.payLeaf 281054822399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 40550400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q83 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4055040000000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q82
   have q84 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558617640000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 81920000 (Real.log 1)) _ q83
   let q85 := Real.log q5
   let q86 := HeckeWeil.Money.scale 40960040960000 q85
   let q87 := Real.log q51
   let q88 := HeckeWeil.Money.scale 40960040960000 q87
   let q89 := q86 + q88
   let q90 := Real.log q76
   let q91 := Real.log q77
   let q92 := HeckeWeil.Money.scale 40960000000000 q91
   let q93 := HeckeWeil.Money.scale 40960000000000 q90 + q92
   let q94 := HeckeWeil.Money.scale 40960040960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q93
   let q95 := q89 + q94
   let q96 := HeckeWeil.Money.scale 40960000000000 q59
   let q97 := Real.log q78
   let q98 := HeckeWeil.Money.scale 40960000000000 q97
   let q99 := q96 + q98
   let q100 := Real.log q30
   let q101 := HeckeWeil.Money.scale 40960000 q100
   let q102 := HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q101
   let q103 := q99 + q102
   let q104 := HeckeWeil.Money.scale 40960000 q67
   let q105 := q104 + HeckeWeil.Money.scale 4096000000000000 q61
   let q106 := q105 + (HeckeWeil.Money.scale 4055040000000000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q107 := q103 + q106
   have q108 := HeckeWeil.Money.payLeft _ _ _ q107 _ (HeckeWeil.Money.payLeft _ _ _ q95 _ q84)
   let q109 := HeckeWeil.Money.scale 281054822399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558617640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 81920000 (Real.log 1)) + q95
   let q110 := q109 + q107
   let q111 := HeckeWeil.Money.scale 281095372799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558617640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 81920000 (Real.log 1)) + q95
   have q112 := HeckeWeil.Money.payScale 4055040000000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q110 (q111 + q107) 1 q108
   have q113 := HeckeWeil.Money.payLeaf 4055040000000000 4055040000000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q114 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 281054822399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1) _ q113
   have q115 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558617640000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 81920000 (Real.log 1)) _ q114
   have q116 := HeckeWeil.Money.payLeft _ _ _ q107 _ (HeckeWeil.Money.payLeft _ _ _ q95 _ q115)
   have q117 := HeckeWeil.Money.payScale 4055040000000000 1 q110
     (HeckeWeil.Money.scale 281054822399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 8110080000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558617640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 81920000 (Real.log 1)) + q95 + q107)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q116
   have q119 := HeckeWeil.Money.payLeaf 4055040000000000 4055040000000000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q120 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q119
   have q121 := HeckeWeil.Money.payRight _ _ _ q103 _ (HeckeWeil.Money.payRight _ _ _ q105 _ q120)
   have q123 := HeckeWeil.Money.payLeaf 81920000 81920000 (Real.log 1)
   have q124 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558617640000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q123
   have q125 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 281054822399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q124
   have q126 := HeckeWeil.Money.payLeft _ _ _ (q103 + (q105 + (HeckeWeil.Money.scale 8110080000000000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ (HeckeWeil.Money.payLeft _ _ _ q95 _ q125)
   have q128 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q129 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q128
   have q130 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8110080000000000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q129
   have q131 := HeckeWeil.Money.payRight _ _ _ q103 _ (HeckeWeil.Money.payRight _ _ _ q105 _ q130)
   let q132 := HeckeWeil.Money.scale 281054822399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558617640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1)) + q95
   let q133 := q103 + (q105 + (HeckeWeil.Money.scale 8110080000000000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q134 := HeckeWeil.Money.payScale 40960000 1 (q132 + q133) (q132 + (q103 + (q105 + (HeckeWeil.Money.scale 8110080000000000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q132 _ q131)
   have q135 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q136 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q135
   have q137 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8110080000000000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q136
   have q138 := HeckeWeil.Money.payRight _ _ _ q103 _ (HeckeWeil.Money.payRight _ _ _ q105 _ q137)
   have q139 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q134 (HeckeWeil.Money.payRight _ _ _ q132 _ q138)
   have q140 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 281054822399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558617640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000 (Real.log 1))) _ (@HeckeWeil.Money.payRight 40960000 q94 _ q89 _ (@HeckeWeil.Money.payLeft 40960000 _ _ q93 _
     (@HeckeWeil.Money.payLeaf 40960040960000 40960000 _)))
   have q143 := HeckeWeil.Money.payLeaf 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558535720000 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q144 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ q143
   have q145 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 281054822399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q144
   let q146 := HeckeWeil.Money.scale 40960081920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q93
   let q147 := q89 + q146
   have q148 := HeckeWeil.Money.payLeft _ _ _ q133 _ (HeckeWeil.Money.payLeft _ _ _ q147 _ q145)
   let q149 := HeckeWeil.Money.scale 281054822399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558535720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) + q147
   have q150 := HeckeWeil.Money.payScale 40960000 2 (q149 + q133)
     (HeckeWeil.Money.scale 281054822399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558617640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) + q147 + q133) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q148
   have q151 := HeckeWeil.Money.payLeaf 122880000 40960000 (Real.log 1)
   have q152 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558617640000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q151
   have q153 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 281054822399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q152
   have q154 := HeckeWeil.Money.payLeft _ _ _ q133 _ (HeckeWeil.Money.payLeft _ _ _ q147 _ q153)
   have q155 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q135
   have q156 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8110080000000000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q155
   have q157 := HeckeWeil.Money.payRight _ _ _ q103 _ (HeckeWeil.Money.payRight _ _ _ q105 _ q156)
   have q159 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8110080000000000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 4096000000000000 _ _ q104 q61 (@HeckeWeil.Money.payLeaf 0 4096000000000000 q61))
   have q160 := HeckeWeil.Money.payRight _ _ _ q149 _ (HeckeWeil.Money.payRight _ _ _ q103 _ q159)
   let q161 := HeckeWeil.Money.scale 0 q61
   let q162 := q104 + q161
   let q163 := q162 + (HeckeWeil.Money.scale 8110080000000000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q164 := q149 + (q103 + q163)
   have q165 := HeckeWeil.Money.payScale 40960000 100000000 q164 (q149 + (q103 + (q105 + (HeckeWeil.Money.scale 8110080000000000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) q61 q160
   have q166 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8110080000000000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payLeft 40960000 q104 _ q161 q67 (@HeckeWeil.Money.payLeaf 40960000 40960000 q67))
   have q167 := HeckeWeil.Money.payRight _ _ _ q149 _ (HeckeWeil.Money.payRight _ _ _ q103 _ q166)
   let q168 := HeckeWeil.Money.scale 81920000 q67 + q161 + (HeckeWeil.Money.scale 8110080000000000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q169 := q103 + q168
   let q170 := q149 + q169
   have q171 := HeckeWeil.Money.payScale 40960000 1 q164 q170 q67 q167
   have q173 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 281054822399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558535720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1))) _ (@HeckeWeil.Money.payLeft 40960040960000 _ q89 q146 q87 (@HeckeWeil.Money.payRight 40960040960000 _ q88 q86 q87
     (@HeckeWeil.Money.payLeaf 0 40960040960000 q87)))
   let q174 := HeckeWeil.Money.scale 0 q87
   let q175 := q86 + q174
   let q176 := HeckeWeil.Money.scale 281054822399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558535720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) + (q175 + q146) + q169
   have q177 := HeckeWeil.Money.payScale 40960000 1000001 q176 q170 q87 (HeckeWeil.Money.payLeft _ _ _ q169 _ q173)
   have q178 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960081920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payLeft 40960000000000 _ _ q92 q90
     (@HeckeWeil.Money.payLeaf 40960000000000 40960000000000 q90))
   have q179 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 281054822399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558535720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q175 _ q178)
   let q180 := HeckeWeil.Money.scale 81920000000000 q90
   let q181 := q180 + q92
   let q182 := HeckeWeil.Money.scale 281054822399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558535720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) + (q175 + (HeckeWeil.Money.scale 40960081920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q181))
   have q183 := HeckeWeil.Money.payScale 40960000 1000000 q176 (q182 + q169) q90 (HeckeWeil.Money.payLeft _ _ _ q169 _ q179)
   have q185 := HeckeWeil.Money.payLeft _ _ _ q168 _ (@HeckeWeil.Money.payLeft 40960000000000 _ q99 q102 q97 (@HeckeWeil.Money.payRight 40960000000000 _ q98 q96 q97 (@HeckeWeil.Money.payLeaf 0 40960000000000 q97)))
   have q186 := HeckeWeil.Money.payLeaf 40960081920000 40960000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   have q187 := HeckeWeil.Money.payRight _ _ _ q175 _ (HeckeWeil.Money.payLeft _ _ _ q181 _ q186)
   have q188 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 281054822399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558535720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1))) _ q187
   let q189 := HeckeWeil.Money.scale 0 q97
   let q190 := q96 + q189 + q102 + q168
   have q191 := HeckeWeil.Money.payLeaf 40960000000000 40960000000000 q91
   have q192 := HeckeWeil.Money.payRight 40960000000000 q92 (HeckeWeil.Money.scale 81920000000000 q91) q180 q91 q191
   have q193 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920081920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q192
   have q194 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 281054822399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558535720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q175 _ q193)
   have q195 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q190 _ q188) (HeckeWeil.Money.payLeft _ _ _ q190 _ q194)
   let q199 := HeckeWeil.Money.scale 81920081920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q181
   have q200 := HeckeWeil.Money.payLeft _ _ _ q199 _ (@HeckeWeil.Money.payLeft 40960000000000 q86 _ q174 q85 (@HeckeWeil.Money.payLeaf 40960040960000 40960000000000 q85))
   have q201 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 281054822399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558535720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1))) _ q200
   have q202 := HeckeWeil.Money.payLeft _ _ _ q168 _ (@HeckeWeil.Money.payLeft 40960000000000 _ _ q102 q59 (@HeckeWeil.Money.payLeft 40960000000000 q96 _ q189 q59 (@HeckeWeil.Money.payLeaf 40960000000000 40960000000000 q59)))
   have q203 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 281054822399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558535720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) + (HeckeWeil.Money.scale 81920040960000 q85 + q174 + q199)) _ q202
   have q204 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q190 _ q201) q203
   have q209 := fun (q205 : 0 < q78) => have q208 := (fun (q206 : q77 ≤ 0) => have q207 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q77) q206 :); (HeckeWeil.Money.absurdLe _ _ q207 q205 :) :);
     (HeckeWeil.Money.refuteLe _ _ q208 :)
   have q215 := HeckeWeil.Money.payLeaf 40960040960000 40960040960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let q216 := HeckeWeil.Money.scale 40960000000000 q85
   have q217 := HeckeWeil.Money.payRight _ _ _ (q216 + q174) _ (HeckeWeil.Money.payLeft _ _ _ q181 _ q215)
   have q218 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 281054822399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558535720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1))) _ q217
   let q219 := HeckeWeil.Money.scale 81920000000000 q59
   let q220 := q219 + q189
   let q221 := q220 + q102
   let q222 := q221 + q168
   have q223 := HeckeWeil.Money.payLeft _ _ _ q199 _ (@HeckeWeil.Money.payLeft 40960040960000 q216 _ q174 q85 (@HeckeWeil.Money.payLeaf 40960000000000 40960040960000 q85))
   have q224 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 281054822399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558535720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1))) _ q223
   have q225 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q222 _ q218) (HeckeWeil.Money.payLeft _ _ _ q222 _ q224)
   have q226 := HeckeWeil.Money.payRight _ _ _ q216 _ (HeckeWeil.Money.payLeaf 0 40960040960000 q87)
   let q227 := q216 + q88
   let q228 := HeckeWeil.Money.scale 40960040960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q181
   have q229 := HeckeWeil.Money.payLeft 40960040960000 (q216 + q174) q227 q228 q87 q226
   have q230 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 281054822399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558535720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1))) _ q229
   have q236 := fun (q231 : 0 < q77) (q232 : 0 ≤ q3) => have q235 := (fun (q233 : q5 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q233 q232) q231 :); (HeckeWeil.Money.refuteLe _ _ q235 :)
   have q240 := HeckeWeil.Money.payLeft _ _ _ q163 _ (@HeckeWeil.Money.payRight 40960000 _ q102 q220 _ (@HeckeWeil.Money.payLeft 40960000 _ _ q101 _ (@HeckeWeil.Money.payLeaf 0 40960000 _)))
   let q241 := q227 + q228
   let q242 := HeckeWeil.Money.scale 281054822399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558535720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) + q241
   have q243 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q242 _ q240) (@HeckeWeil.Money.payRight 40960000 _ q222 q242 q67 (@HeckeWeil.Money.payRight 40960000 q163 q168 q221 q67 q166))
   have q244 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q100)
   have q245 := HeckeWeil.Money.payLeft _ _ _ q163 _ (HeckeWeil.Money.payRight _ _ _ q220 _ q244)
   have q249 := HeckeWeil.Money.payLeaf 0 281054822399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1
   have q250 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4055040000000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q249
   have q251 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558535720000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) _ q250
   let q252 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 81920000 q100
   let q253 := q220 + q252
   let q254 := q253 + q163
   have q255 := HeckeWeil.Money.payLeft _ _ _ q254 _ (HeckeWeil.Money.payLeft _ _ _ q241 _ q251)
   let q256 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558535720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) + q241 + q254
   have q257 := HeckeWeil.Money.payScale 40550399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971606659853572 6931 q256 (q242 + q254) 1 q255
   have q258 := HeckeWeil.Money.payLeaf 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558535720000 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716066598535720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q259 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ q258
   have q260 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q259
   have q261 := HeckeWeil.Money.payLeft _ _ _ q254 _ (HeckeWeil.Money.payLeft _ _ _ q241 _ q260)
   let q262 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 811007999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999432174157071440000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) + q241 + q254
   have q263 := HeckeWeil.Money.payScale 40550399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971606659853572 10000 q256 q262 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q261
   have q264 := HeckeWeil.Money.payLeaf 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716066598725930000 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558345510000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q265 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ q264
   have q266 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q265
   have q267 := HeckeWeil.Money.payLeft _ _ _ q254 _ (HeckeWeil.Money.payLeft _ _ _ q241 _ q266)
   let q268 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716066598725930000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) + q241 + q254
   have q269 := HeckeWeil.Money.payScale 40550399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971610755834551 10000 q268 q262 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q267
   have q270 := HeckeWeil.Money.payLeaf 0 281095372799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1
   have q271 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4055040000000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q270
   have q272 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716066598725930000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) _ q271
   have q273 := HeckeWeil.Money.payLeft _ _ _ q254 _ (HeckeWeil.Money.payLeft _ _ _ q241 _ q272)
   let q274 := HeckeWeil.Money.scale 281095372799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716066598725930000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) + q241 + q254
   have q275 := HeckeWeil.Money.payScale 40550399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999971610755834551 6932 q268 q274 1 q273
   have q276 := HeckeWeil.Money.payLeaf 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716066598535720000 190210000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q277 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ q276
   have q278 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 281095372799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q277
   have q279 := HeckeWeil.Money.payLeft _ _ _ q254 _ (HeckeWeil.Money.payLeft _ _ _ q241 _ q278)
   let q280 := HeckeWeil.Money.scale 281095372799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716066598535720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) + q241
   let q281 := q280 + q254
   have q282 := HeckeWeil.Money.payScale 10000 19021 q281 q274 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q279
   have q283 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q128
   have q284 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8110080000000000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q283
   have q285 := HeckeWeil.Money.payRight _ _ _ q253 _ (HeckeWeil.Money.payRight _ _ _ q162 _ q284)
   let q286 := q162 + (HeckeWeil.Money.scale 8110080000000000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q287 := q253 + q286
   have q288 := HeckeWeil.Money.payScale 10000 4096 q281 (q280 + q287) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q280 _ q285)
   have q292 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960040960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (@HeckeWeil.Money.payLeft 40960000000000 _ q180 q92 q90
     (@HeckeWeil.Money.payLeaf 40960000000000 40960000000000 q90))
   have q293 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 281095372799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716066598535720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1))) _ (HeckeWeil.Money.payRight _ _ _ q227 _ q292)
   have q294 := HeckeWeil.Money.payRight _ _ _ q219 _ (HeckeWeil.Money.payLeaf 0 40960000000000 q97)
   have q295 := HeckeWeil.Money.payLeft _ _ _ q286 _ (HeckeWeil.Money.payLeft _ _ _ q252 _ q294)
   let q296 := HeckeWeil.Money.scale 281095372799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716066598535720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) + (q227 + q94)
   have q299 := HeckeWeil.Money.payLeaf 40960000000000 40960000 q85
   have q300 := HeckeWeil.Money.payLeft _ _ _ q94 _ (HeckeWeil.Money.payLeft _ _ _ q88 _ q299)
   have q301 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 281095372799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716066598535720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1))) _ q300
   let q302 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q101
   let q303 := q219 + q98 + q302
   have q304 := HeckeWeil.Money.payLeft _ _ _ (q303 + q286) _ q301
   have q306 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4055040000000000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 4055040000000000 q161 _ q104 q61 (@HeckeWeil.Money.payLeaf 0 4055040000000000 q61))
   let q307 := HeckeWeil.Money.scale 281095372799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716066598535720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) + q95
   have q308 := HeckeWeil.Money.payRight _ _ _ q307 _ (HeckeWeil.Money.payRight _ _ _ q303 _ q306)
   let q310 := q104 + HeckeWeil.Money.scale 4055040000000000 q61 + (HeckeWeil.Money.scale 4055040000000000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q311 := HeckeWeil.Money.payLeft _ _ _ q310 _ (@HeckeWeil.Money.payLeft 40960000000000 q99 _ q302 q59 (@HeckeWeil.Money.payLeft 40960000000000 q96 q219 q98 q59 (@HeckeWeil.Money.payLeaf 40960000000000 40960000000000 q59)))
   have q312 := HeckeWeil.Money.payLeaf 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716066598535720000 40960000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q313 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ q312
   have q314 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 281095372799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q313
   let q315 := q99 + q302
   let q316 := q315 + q310
   have q317 := HeckeWeil.Money.payLeft _ _ _ q316 _ (HeckeWeil.Money.payLeft _ _ _ q95 _ q314)
   let q318 := HeckeWeil.Money.scale 281095372799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558535720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) + q95
   have q319 := HeckeWeil.Money.payScale 40960000000000 1 (q307 + q316) (q318 + q316) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q317
   have q320 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4055040000000000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (@HeckeWeil.Money.payRight 40960000000000 _ _ q104 q61
     (@HeckeWeil.Money.payLeaf 4055040000000000 40960000000000 q61))
   have q321 := HeckeWeil.Money.payRight _ _ _ q318 _ (HeckeWeil.Money.payRight _ _ _ q315 _ q320)
   have q323 := HeckeWeil.Money.payLeaf 81920000 40960000 (Real.log 1)
   have q324 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558535720000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q323
   have q325 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 281095372799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q324
   let q326 := q315 + q106
   have q327 := HeckeWeil.Money.payLeft _ _ _ q326 _ (HeckeWeil.Money.payLeft _ _ _ q95 _ q325)
   have q328 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log 1)) _ q143
   have q329 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 281095372799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q328
   have q330 := HeckeWeil.Money.payLeft _ _ _ q326 _ (HeckeWeil.Money.payLeft _ _ _ q95 _ q329)
   have q331 := HeckeWeil.Money.payScale 40960000 2 (HeckeWeil.Money.scale 281095372799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999803205759445107532 1 + HeckeWeil.Money.scale 4055040000000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 405503999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999716107558535720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 81920000 (Real.log 1)) + q95 + q326) (q111 + q326) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q330
   have q332 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q333 := HeckeWeil.Money.payRight _ _ _ q99 _ (HeckeWeil.Money.payLeft _ _ _ q101 _ q332)
   have q334 := HeckeWeil.Money.payRight _ _ _ q111 _ (HeckeWeil.Money.payLeft _ _ _ q106 _ q333)
   have q340 := fun (q56 : q29 = q30 → 0 < q5 → q5 ≤ q29 → 0 < q30) (q57 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (q58 : q59 ≤ HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q61) (q62 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q61) (q63 : q30 ≤ q5) (q64 : q5 ≤ q29) (q65 : q29 = q30)
     (q66 : HeckeWeil.Money.scale 100000000 q61 = HeckeWeil.Money.scale 1 q67) (q68 : 0 ≤ q3) (q69 : HeckeWeil.Money.scale 19021 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0))) (q70 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q71 : Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q72 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q73 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q74 : Real.log 1 = 0) (q75 : q76 < q78)
     (q79 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q80 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) =>
     have q118 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q112 q117 (@HeckeWeil.Money.flipEq _ _ q80) :); have q122 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q116 (HeckeWeil.Money.payRight _ _ _ q109 _ q121) (@HeckeWeil.Money.flipEq _ _ q79) :);
     have q127 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 81920000 _) q126 (HeckeWeil.Money.flipEq _ _ q74) :); have q141 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q139 (HeckeWeil.Money.payLeft _ _ _ q133 _ q140)
     (@HeckeWeil.Money.flipEq _ _ q71) :); have q142 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q118 q122) (HeckeWeil.Money.stepLL _ _ _ q127 q141) :); have q158 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q150 q154) (HeckeWeil.Money.payRight _ _ _ q149 _ q157) (@HeckeWeil.Money.flipEq _ _ q70) :); have q172 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q165 q171 (@HeckeWeil.Money.weakenEq _ _ q66) :);
     have q289 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q269 q275 q72) (HeckeWeil.Money.payLe _ _ _ _ _ _ q282 q288 q69) :); have q290 := (HeckeWeil.Money.stepTT _ _ _
     (HeckeWeil.Money.payLt _ _ _ _ _ _ q257 q263 q73) q289 :); have q309 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 4055040000000000 _ _ _ _ (@HeckeWeil.Money.payRight 4055040000000000 _ q286 q303 _
     (@HeckeWeil.Money.payRight 4055040000000000 _ _ q162 _ q120))) q308 q62 :); have q322 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q307 _ q311) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q319 q321) q58 :);
     have q335 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q327 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q331 q334) q57 :); have q336 := (HeckeWeil.Money.stepLL _ _ _ q309 (HeckeWeil.Money.stepLL _ _ _ q322 q335) :); have q339 := (fun
     (q81 : 0 ≤ q51) => have q184 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q177 q183 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpQ q51 1000000 999999 q81)) :); have q196 := (HeckeWeil.Money.DB.rpNN _
     (HeckeWeil.Money.NormLemma.qp 1000000 999999) q81 :); have q197 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepLT _ _ _ q196 q75) :); have q198 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q182 _ q185) q195 (HeckeWeil.Money.weakenEq _ _ q197) :); have q210 := (HeckeWeil.Money.protectCut _ q209 (HeckeWeil.Money.stepLT _ _ _ q196 q75) :); have q211 := (HeckeWeil.Money.weakenEq _ _
     (HeckeWeil.Money.DB.mulLogP _ _ q210) :); have q212 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q190 _ q194) q204 q211 :); have q213 := (HeckeWeil.Money.stepLL _ _ _ q184
     (HeckeWeil.Money.stepLL _ _ _ q198 q212) :); have q214 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q158 q172) q213 :); have q237 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q5)
     (HeckeWeil.Money.protectCut _ q236 q210 q68) :); have q238 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q237) :); have q239 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q225
     (HeckeWeil.Money.payLeft _ _ _ q222 _ q230) q238 :); have q246 := (q56 q65 (HeckeWeil.Money.protectCut _ q236 q210 q68) q64 :); have q247 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q246) :);
     have q248 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q243 (HeckeWeil.Money.payRight _ _ _ q242 _ q245) q247 :); have q291 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q239 q248) q290 :);
     have q297 := (HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 1000000 999999) q237 :); have q298 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q287 _ q293) (HeckeWeil.Money.payRight _ _ _ q296 _ q295)
     (HeckeWeil.Money.DB.logPosLt _ _ q297 q75) :); have q305 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 40960000 _ _ q296 q100 (@HeckeWeil.Money.payLeft 40960000 _ _ q286 q100
     (@HeckeWeil.Money.payRight 40960000 _ q252 _ q100 q244))) q304 (@HeckeWeil.Money.Bridge.cmpLe _ q30 q100 (@HeckeWeil.Money.Bridge.right q30) _ q5 q85 (HeckeWeil.Money.Bridge.right q5) q246 q63) :);
     have q337 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTL _ _ _ q298 q305) q336 :); have q338 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q142 q214) (HeckeWeil.Money.stepTT _ _ _ q291 q337) :);
     (HeckeWeil.Money.crash _ q338 :) :); (HeckeWeil.Money.refuteLe _ _ q339 :)
   have q345 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q30) _ (HeckeWeil.Money.payLeaf 0 1 q29)
   have q346 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q29) _ (HeckeWeil.Money.payLeaf 1 1 q30)
   have q352 := fun (q341 : q29 = q30) (q342 : 0 < q5) (q343 : q5 ≤ q29) => have q347 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q34 _ q345) (HeckeWeil.Money.payRight _ _ _ q34 _ q346)
     (HeckeWeil.Money.weakenEq _ _ q341) :); have q348 := (HeckeWeil.Money.stepLT _ _ _ q347 (@HeckeWeil.Money.payLt 0 _ _ _ _ q5 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 q34 _ _ q5
     (@HeckeWeil.Money.payLeaf 1 1 q5)) q342) :); have q351 := (fun (q344 : q30 ≤ 0) => have q349 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q30 _ (@HeckeWeil.Money.payRight 1 _ _ _ q30 q346)
     (@HeckeWeil.Money.payZero 1 _) q344) (@HeckeWeil.Money.payLe 1 _ _ _ q5 q29 (@HeckeWeil.Money.payLeft 1 q34 _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5)) (HeckeWeil.Money.payRight _ _ _ q34 _ q345) q343) :); (HeckeWeil.Money.crash _
     (HeckeWeil.Money.stepTL _ _ _ q348 q349) :) :); (HeckeWeil.Money.refuteLe _ _ q351 :)
   have q353 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q2)
   have q354 := HeckeWeil.Money.DB.addPN _ _ HeckeWeil.Money.DB.onePos q353
   let q357 : ℝ := Nat.cast u.Y
   let q361 := HeckeWeil.Money.scale 2 q60
   have q362 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q2) _ (HeckeWeil.Money.payLeaf 1 1 1)
   let q363 := HeckeWeil.Money.scale 0 q3
   let q364 := q363 + (HeckeWeil.Money.scale 2 q357 + q361)
   have q365 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 1) _ (HeckeWeil.Money.payLeaf 1 1 q2)
   have q366 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q364 _ q362) (HeckeWeil.Money.payLeft _ _ _ q364 _ q365)
   have q368 := HeckeWeil.Money.payLeft _ _ _ q361 _ (HeckeWeil.Money.payLeaf 0 2 q357)
   let q369 := HeckeWeil.Money.scale 2 1 + HeckeWeil.Money.scale 2 q2
   have q370 := HeckeWeil.Money.payRight _ _ _ q369 _ (HeckeWeil.Money.payRight _ _ _ q363 _ q368)
   have q371 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q357) _ (HeckeWeil.Money.payLeaf 2 2 q60)
   have q372 := HeckeWeil.Money.payRight _ _ _ q369 _ (HeckeWeil.Money.payRight _ _ _ q363 _ q371)
   let q374 := HeckeWeil.Money.scale 4 q60
   have q375 := HeckeWeil.Money.payLeft _ _ _ q374 _ (HeckeWeil.Money.payLeaf 0 1 q357)
   let q376 := HeckeWeil.Money.scale 1 1 + HeckeWeil.Money.scale 2 q2
   have q377 := HeckeWeil.Money.payRight _ _ _ q376 _ (HeckeWeil.Money.payRight _ _ _ q363 _ q375)
   have q379 := HeckeWeil.Money.payScale 1 2 (q376 + (q363 + (HeckeWeil.Money.scale 1 q357 + q361))) (q376 + (q363 + (HeckeWeil.Money.scale 1 q357 + q374))) q60 (@HeckeWeil.Money.payRight 2 _ _ q376 q60
     (@HeckeWeil.Money.payRight 2 _ _ q363 q60 (@HeckeWeil.Money.payRight 2 q361 q374 _ q60 (HeckeWeil.Money.payLeaf 2 2 q60))))
   have q381 := HeckeWeil.Money.payLeft _ _ _ q361 _ (HeckeWeil.Money.payLeaf 1 1 q357)
   have q382 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q3) _ q381
   have q383 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 1 + HeckeWeil.Money.scale 1 q2) _ q382
   have q388 := fun (q355 : q3 = q3) (q356 : q357 ≤ q60) (q358 : 1 ≤ q357) (q359 : q2 ≤ q357) => have q367 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ q3 (@HeckeWeil.Money.payLeft 1 _ _ _ q3
     (@HeckeWeil.Money.payLeaf 0 1 q3))) q366 (HeckeWeil.Money.weakenEq _ _ q355) :); have q373 := (HeckeWeil.Money.stepLL _ _ _ q367 (HeckeWeil.Money.payLe _ _ _ _ _ _ q370 q372 q356) :); have q378 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payLeft 1 _ q369 _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (HeckeWeil.Money.payLeaf 1 1 1))) q377 q358 :); have q384 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ q376 _ q2
     (@HeckeWeil.Money.payRight 1 _ _ _ q2 (HeckeWeil.Money.payLeaf 1 1 q2))) q383 q359 :); have q387 := (fun (q360 : q361 < q3) => have q380 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q379 (@HeckeWeil.Money.payRight 1 _ _ q376 q3
     (@HeckeWeil.Money.payLeft 1 q363 _ _ q3 (@HeckeWeil.Money.payLeaf 0 1 q3))) q360 :); have q385 := (HeckeWeil.Money.stepLT _ _ _ q378 (HeckeWeil.Money.stepTL _ _ _ q380 q384) :); (HeckeWeil.Money.crash _
     (HeckeWeil.Money.stepLT _ _ _ q373 q385) :) :); (HeckeWeil.Money.refuteLt _ _ q387 :)
   have q389 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 8)
   have q390 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 7)
   have q391 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 7
   have q392 := HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
   have q393 := HeckeWeil.Money.NormLemma.tr _ _ _ q390 (HeckeWeil.Money.NormLemma.tr _ _ _ q391 q392)
   have q394 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 8) q393
   have q395 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q394) (HeckeWeil.Money.NormLemma.qp_inv 99999999 0)
   have q396 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q395
   have q397 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 99999999)
   have q398 := HeckeWeil.Money.NormLemma.tr _ _ _ q389 (HeckeWeil.Money.NormLemma.tr _ _ _ q396 q397)
   have q399 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 8) q398
   have q400 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q24) q399
   have q401 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q357) q400
   have q402 := HeckeWeil.Money.Translate.yes _ _ q401 (y_small u)
   have q403 := HeckeWeil.Money.Translate.nWhole _ _ (HeckeWeil.Money.NormLemma.rr q357)
   have q404 := HeckeWeil.Money.Translate.unitP _ q403 (@HeckeWeil.Money.stepTL _ _ q357 (@Real.exp_pos _) (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ q357 _ q357 (HeckeWeil.Money.NormLemma.co Real.exp _ _ q23)
     (HeckeWeil.Money.NormLemma.rr q357)) (@y_big u)))
   have q405 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.rr q357)
   have q406 := HeckeWeil.Money.Translate.yes _ _ q405 (And.right (dim_bounds u))
   have q407 := HeckeWeil.Money.protectCut _ q388 (HeckeWeil.Money.NormLemma.rr q3) q402 q404 q406
   have q408 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q3) _ q361 _ (@HeckeWeil.Money.Bridge.dyadic _ q60 q61 (@HeckeWeil.Money.Bridge.right q60) 1) q354 q407
   have q412 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q60 + HeckeWeil.Money.scale 1 (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 0 1 q357)
   have q413 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _
     (HeckeWeil.Money.payLeaf 1 1 q60)
   have q414 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q357) _ q413
   have q419 := fun (q409 : q357 ≤ q60) (q410 : Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) ≤ q357) =>
     have q416 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _))) q412 q410 :); have q418 := (fun (q411 : q60 < Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) => have q415 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q414 (@HeckeWeil.Money.payRight 1 _ _ _ _
     (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _))) q411 :); have q417 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q412 q414 q409) (HeckeWeil.Money.stepTL _ _ _ q415 q416) :);
     (HeckeWeil.Money.crash _ q417 :) :); (HeckeWeil.Money.refuteLt _ _ q418 :)
   have q420 := HeckeWeil.Money.protectCut _ q419 q402 (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ q357 _ q357 (HeckeWeil.Money.NormLemma.co Real.exp _ _ q23) (HeckeWeil.Money.NormLemma.rr q357)) (@y_big u))
   have q421 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right q60) (@Real.exp_pos _) q420
   have q422 := HeckeWeil.Money.stepTL _ _ _ q43 (HeckeWeil.Money.flipEq _ _ q46)
   have q423 := HeckeWeil.Money.DB.logPosLe _ _ q422 (HeckeWeil.Money.weakenEq _ _ q46)
   have q424 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q24)
   have q425 := HeckeWeil.Money.relax _ _ HeckeWeil.Money.DB.onePos
   have q426 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
   have q427 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) (@HeckeWeil.Money.NormLemma.tr _ _ q51 (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (@HeckeWeil.Money.NormLemma.rr q5)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q5 _))
   have q428 := HeckeWeil.Money.NormLemma.tr _ _ _ q427 (@HeckeWeil.Money.NormLemma.tr _ _ q78 (@HeckeWeil.Money.NormLemma.ticomm q3 q51) (@HeckeWeil.Money.NormLemma.tiass _ q5 q3))
   have q429 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1000001) (10 ^ 6)
   have q430 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 5)
   have q431 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 5
   have q432 := HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
   have q433 := HeckeWeil.Money.NormLemma.tr _ _ _ q430 (HeckeWeil.Money.NormLemma.tr _ _ _ q431 q432)
   have q434 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 6) q433
   have q435 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q434) (HeckeWeil.Money.NormLemma.qp_inv 999999 0)
   have q436 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1000000) q435
   have q437 := HeckeWeil.Money.NormLemma.qp_mul 1000000 0 0 999999 1000000 999999 rfl
   have q438 := HeckeWeil.Money.NormLemma.tr _ _ _ q429 (HeckeWeil.Money.NormLemma.tr _ _ _ q436 q437)
   have q439 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1000001 6) q438
   have q440 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q51 (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (@HeckeWeil.Money.NormLemma.rr q5) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q5 _)) q439
   have q441 := HeckeWeil.Money.Translate.r_le q4 (@HPow.hPow ℝ ℝ ℝ _ (L u) (OfScientific.ofScientific 1000001 true 6)) _ _ q428 q440
   have q443 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q446 := fun (q1 : @Not (@LE.le ℝ _ q4 (@HPow.hPow ℝ ℝ ℝ _ (L u) (OfScientific.ofScientific 1000001 true 6)))) => have q442 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q441 q1) :);
     have q444 := (HeckeWeil.Money.protectCut _ q340 (HeckeWeil.Money.protectCut _ q352) (@HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _
     (HeckeWeil.Money.Bridge.dyadic _ _ _ q6 2) HeckeWeil.Money.DB.onePos q17) q408 q421 q48 q423 (HeckeWeil.Money.DB.rpLog _ _ _ q41 q42) (HeckeWeil.Money.DB.rpQ _ 0 99999999 q424) (HeckeWeil.Money.DB.addNN _ _ q425 q353) q426
     (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one q442 (@Real.log_exp _) q443 :);
     have q445 := (HeckeWeil.Money.protectCut _ q55 (HeckeWeil.Money.relax _ _ q444) :); (HeckeWeil.Money.badPair _ _ q49 q445 :)
   exact Classical.byContradiction q446)

def f : ℝ := u.X ^ 60 / u.P
lemma f_pos : 0 < u.f := by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.base.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                             let q3 : ℝ := Nat.cast (Param.r u.base)
                             have q4 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                               (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr _)))
                             have q5 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q4
                             have q6 := HeckeWeil.Money.Translate.yes _ _ q5 (Param.r_eq u.base)
                             have q7 := HeckeWeil.Money.stepTL _ _ _ q2 (HeckeWeil.Money.flipEq _ _ q6)
                             have q8 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
                               (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (HeckeWeil.Money.NormLemma.rr q3) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q3 99))
                             have q9 := HeckeWeil.Money.Translate.r_le _ _ _ _ q8 (HeckeWeil.Money.NormLemma.rr (P u))
                             have q10 := HeckeWeil.Money.Translate.yes _ _ q9 (@And.left _ _ (@P_bounds u))
                             have q11 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q7) q10
                             have q16 := fun (q12 : (P u)⁻¹ ≤ 0) => have q15 := (fun (q13 : 0 < P u) => have q14 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame (P u)) q13 :); (HeckeWeil.Money.absurdLt _ _ q14 q12 :) :);
                               (HeckeWeil.Money.refuteLt _ _ q15 :)
                             let q18 := q3 ^ 60
                             have q23 := fun (q17 : (P u)⁻¹ * q18 ≤ 0) (q19 : 0 < q18) => have q22 := (fun (q20 : 0 < (P u)⁻¹) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPP _ _ q20 q19) q17 :);
                               (HeckeWeil.Money.refuteLt _ _ q22 :)
                             have q24 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q3 (Nat.cast (OfNat.ofNat (nat_lit 60)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 60) (@HeckeWeil.Money.NormLemma.tr _ _ q18
                               (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (HeckeWeil.Money.NormLemma.rr q3) (@HeckeWeil.Money.NormLemma.qp_nat 59)) (@HeckeWeil.Money.NormLemma.rpnat q3 59))
                             have q25 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q24 (HeckeWeil.Money.NormLemma.rr ((P u)⁻¹))
                             have q26 := HeckeWeil.Money.NormLemma.tr _ _ _ q25 (HeckeWeil.Money.NormLemma.ticomm q18 ((P u)⁻¹))
                             have q27 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv (X u ^ 60) (P u)) q26
                             have q28 := HeckeWeil.Money.Translate.r_lt _ (f u) _ _ (HeckeWeil.Money.NormLemma.rr 0) q27
                             have q32 := fun (q1 : ¬0 < f u) => have q29 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q28 q1) :); have q30 := (HeckeWeil.Money.protectCut _ q23 q29
                               (HeckeWeil.Money.DB.evenPos _ 60 q7) :); (HeckeWeil.Money.badPair _ _ q11 (HeckeWeil.Money.protectCut _ q16 q30) :)
                             exact Classical.byContradiction q32)

/-- The combination entering the height cost. -/
lemma height_factor :
    u.P * u.f ^ (1 + 1 / (u.dim : ℝ)) ≤ 1 := by
  rw [Real.rpow_add u.f_pos, Real.rpow_one, ← mul_assoc]
  have h : u.P * u.f = u.X ^ 60 := by
    unfold f; field_simp [u.P_pos.ne']
  rw [h]
  apply le_of_pow_le_pow_left₀ u.dim_pos.ne' (by norm_num)
  rw [one_pow, mul_pow, ← Real.rpow_mul_natCast u.f_pos.le]
  rw [one_div, inv_mul_cancel₀ (by exact_mod_cast u.dim_pos.ne'), Real.rpow_one]
  unfold f
  rw [← mul_div_assoc, div_le_iff₀ u.P_pos, one_mul, u.P_eq, ← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ (by (set_option backward.isDefEq.respectTransparency false in
                               have q3 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                               have q4 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.base.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                               have q5 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                 (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr _)))
                               have q6 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q3 q5) (Param.r_eq u.base)
                               have q7 := HeckeWeil.Money.stepTL _ _ _ q4 (HeckeWeil.Money.flipEq _ _ q6)
                               have q8 := HeckeWeil.Money.Translate.unitP _ (HeckeWeil.Money.Translate.nWhole _ _ q3) q7
                               have q9 := fun (q1 : ¬1 ≤ X u) => have q2 := (HeckeWeil.Money.refuteLe _ (Nat.cast (Param.r u.base)) q1 :); (HeckeWeil.Money.badPair _ _ q2 q8 :)
                               exact Classical.byContradiction q9)) (by omega)

def D : ℕ := u.big.D
lemma D_eq : u.D = u.r ^ u.stride := by
  rw [D, Param.D_eq, u.big_r, ← pow_mul]
  rw [stride, Nat.mul_left_comm, Nat.mul_assoc]
lemma D_dyadic : u.D = 2 ^ (u.stride * u.t) := by
  rw [u.D_eq, u.r_eq, ← pow_mul, Nat.mul_comm]
lemma D_pos : 0 < u.D := u.big.D_pos
instance : NeZero u.D := ⟨u.D_pos.ne'⟩

lemma D_real : (u.D : ℝ) = u.P ^ B := by
  rw [D, Param.D_real, P, Param.P, ← pow_mul]

def d : ℕ := u.big.d
lemma d_eq : u.d = u.big.r ^ 10000 := u.big.d_eq
lemma d_dyadic : u.d = 2 ^ (10000 * u.big.t) := u.big.d_dyadic
lemma d_pos : 0 < u.d := u.big.d_pos
instance : NeZero u.d := ⟨u.d_pos.ne'⟩

lemma d_real : (u.d : ℝ) = u.P ^ 100 := by
  rw [d, Param.d_real, P, Param.P, ← pow_mul]

def W : ℕ := u.big.W
lemma W_eq : u.W = u.big.r ^ 6000100 := u.big.W_eq
lemma W_dyadic : u.W = 2 ^ (6000100 * u.big.t) := u.big.W_dyadic
lemma W_pos : 0 < u.W := u.big.W_pos
instance : NeZero u.W := ⟨u.W_pos.ne'⟩

lemma W_real : (u.W : ℝ) = u.P ^ 60001 := by
  rw [W, Param.W_real, P, Param.P, ← pow_mul]

abbrev Γ := Fin (2 * u.dim) → ZMod u.D
abbrev Box := Fin u.d → Fin u.W

lemma card_Γ : Nat.card u.Γ = u.D ^ (2 * u.dim) := by
  rw [Γ, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]

def g := Real.log (Nat.card u.Γ)
lemma g_eq : u.g = (u.steps : ℝ) * u.h := by
  rw [g, u.card_Γ, u.D_eq, ← pow_mul, Nat.cast_pow, Real.log_pow]
  rfl

lemma g_pos : 0 < u.g := by (set_option backward.isDefEq.respectTransparency false in
                             let q3 : ℝ := Nat.cast u.base.t
                             let q4 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q3)
                             let q5 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q3
                             let q7 := Real.log (Nat.cast (Param.r u.base))
                             let q10 := HeckeWeil.Money.scale 0 q5
                             let q11 := HeckeWeil.Money.scale 1 q4
                             have q12 := HeckeWeil.Money.payLeft 1 q10 (HeckeWeil.Money.scale 1 q5) q11 q5 (HeckeWeil.Money.payLeaf 0 1 q5)
                             have q13 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q7) _ q12
                             have q14 := HeckeWeil.Money.payRight 1 q11 (HeckeWeil.Money.scale 2 q4) q10 q4 (HeckeWeil.Money.payLeaf 1 1 q4)
                             have q15 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q7) _ q14
                             have q21 := fun (q2 : q4 = q5) (q6 : q4 ≤ q7) (q8 : 0 < q5) => have q16 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q13 q15 (HeckeWeil.Money.flipEq _ _ q2) :); have q17 := (HeckeWeil.Money.stepLL _ _ _ q16
                               (@HeckeWeil.Money.payLe 1 _ _ _ q4 q7 q15 (@HeckeWeil.Money.payLeft 1 _ _ _ q7 (@HeckeWeil.Money.payLeaf 1 1 q7)) q6) :); have q20 := (fun (q9 : q7 ≤ 0) => have q18 := (HeckeWeil.Money.stepTL _ _ _
                               (@HeckeWeil.Money.payLt 0 _ _ _ _ q5 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payRight 1 _ _ _ q5 q12) q8) (@HeckeWeil.Money.payLe 1 _ _ _ q7 _ (@HeckeWeil.Money.payLeft 1 _ _ _ q7
                               (@HeckeWeil.Money.payLeaf 1 1 q7)) (@HeckeWeil.Money.payZero 1 _) q9) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q17 q18) :) :); (HeckeWeil.Money.refuteLe _ _ q20 :)
                             have q22 := HeckeWeil.Money.NormLemma.ticomm q3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                             have q23 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                             have q24 := HeckeWeil.Money.DB.rpPos _ q3 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                             have q25 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                             have q26 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q3 q3
                               (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q3)))
                             have q27 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q25 q26) (Param.r_eq u.base)
                             have q28 := HeckeWeil.Money.DB.logPosLe _ _ q24 (HeckeWeil.Money.flipEq _ _ q27)
                             have q37 := fun (q29 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q30 : HeckeWeil.Money.scale 10000 (Real.log
                               (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q32 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                               (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q29 :);
                               have q33 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                               (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q30 :); have q36 := (fun (q31 : Real.log
                               (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q34 := (HeckeWeil.Money.stepTL _ _ _ q33 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                               (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q31) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q32 q34) :) :); (HeckeWeil.Money.refuteLe _ _ q36 :)
                             have q38 := HeckeWeil.Money.protectCut _ q37 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                             have q39 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                             have q40 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                               (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                               (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                             have q41 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q40
                             have q42 := HeckeWeil.Money.NormLemma.tr _ _ _ q41 (@HeckeWeil.Money.NormLemma.ti1' _)
                             have q43 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q42
                             have q44 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q43) (HeckeWeil.Money.NormLemma.rr q3)
                             have q45 := HeckeWeil.Money.Translate.yes _ _ q44 (Param.t_big u.base)
                             have q46 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q45
                             have q47 := HeckeWeil.Money.protectCut _ q21 (HeckeWeil.Money.DB.rpLog _ _ _ q22 q23) q28 (HeckeWeil.Money.DB.mulPP _ _ q38 q46)
                             have q48 := HeckeWeil.Money.NormLemma.rr (Nat.cast (steps u))
                             have q49 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) q48
                             have q50 := HeckeWeil.Money.Translate.yes _ _ q49 (And.left (steps_bounds u))
                             have q51 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q50
                             have q52 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast (steps u)) q7
                             have q53 := HeckeWeil.Money.Translate.r_eq _ (Nat.cast (steps u) * h u) _ _ (HeckeWeil.Money.NormLemma.rr (g u)) q52
                             have q54 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ q53 (g_eq u))
                             have q55 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.mulPP _ _ q47 q51) q54
                             have q57 := fun (q1 : ¬0 < g u) => HeckeWeil.Money.badPair _ _ q55 (HeckeWeil.Money.refuteLt _ _ q1)
                             exact Classical.byContradiction q57)

end ParamV

variable {u : ParamV}

def IsEdgeV (e : Fin u.d → ℤ) : Prop := (∀ i, |e i| ≤ 1) ∧ e ≠ 0

def tagV (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) (x : u.Box) (z : u.Γ) (b : Fin u.r) : u.Γ :=
  (∑ i, ((x i : ℤ) + b * e i) • q i) + z

def horizV (q : Fin u.d → u.Γ) (x : u.Box) : u.Γ := ∑ i, (x i : ℤ) • q i

namespace ParamV

variable {g₀ : ℕ}

lemma tendsto_Y : Tendsto Y (largeV g₀) atTop :=
  tendsto_comap.mono_left inf_le_left

lemma tendsto_t : Tendsto t (largeV g₀) atTop :=
  tendsto_atTop_mono (fun u => show u.Y ≤ u.t by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 : ℝ := Nat.cast u.base.t
                                                  let q3 := q2 ^ HeckeWeil.Money.NormLemma.qp 0 99999999
                                                  let q4 := Real.log q3
                                                  let q5 := HeckeWeil.Money.scale 100000000 q4
                                                  let q6 := Real.log q2
                                                  let q7 := HeckeWeil.Money.scale 100000000 q6
                                                  let q8 := q5 + (q7 + HeckeWeil.Money.scale 99999999 (Real.log (Real.exp
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                                                  let q9 := HeckeWeil.Money.scale 6930999930690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 99999999
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 9999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q8
                                                  have q10 := HeckeWeil.Money.payScale 99999999 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q9
                                                    (HeckeWeil.Money.scale 6931999930680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 99999999
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 9999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q8) 1
                                                    (@HeckeWeil.Money.payLeft 999999990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ _ _
                                                    (@HeckeWeil.Money.payLeft 999999990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ _ _
                                                    (@HeckeWeil.Money.payLeaf 6930999930690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 999999990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
                                                  have q11 := HeckeWeil.Money.payLeaf 99999999 99999999 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                  have q12 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 9999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0))) _ q11
                                                  have q13 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6930999930690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) _ q12
                                                  have q14 := HeckeWeil.Money.payScale 99999999 1 q9
                                                    (HeckeWeil.Money.scale 6930999930690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 199999998
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 9999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q8) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                    (HeckeWeil.Money.payLeft _ _ _ q8 _ q13)
                                                  have q15 := HeckeWeil.Money.payLe _ _ _ _ _ _ q10 q14 (@HeckeWeil.Money.flipEq _ _
                                                    (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                  have q16 := HeckeWeil.Money.payLeaf 99999999 99999999 (Real.log (Real.exp
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                  have q17 := HeckeWeil.Money.payRight _ _ _ q5 _ (HeckeWeil.Money.payRight _ _ _ q7 _ q16)
                                                  have q18 := HeckeWeil.Money.payRight _ _ _
                                                    (HeckeWeil.Money.scale 6930999930690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 99999999
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 9999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q17
                                                  have q19 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q8 _ q13) q18 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                                  let q20 := HeckeWeil.Money.scale 0 q4
                                                  let q21 := q7 + HeckeWeil.Money.scale 199999998 (Real.log (Real.exp
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                  let q22 := HeckeWeil.Money.scale 6930999930690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 99999999
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 9999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q20 + q21)
                                                  have q23 := HeckeWeil.Money.payScale 1 100000000 q22
                                                    (HeckeWeil.Money.scale 6930999930690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 99999999
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 9999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q5 + q21)) q4 (@HeckeWeil.Money.payRight 100000000 _ _ _ q4 (@HeckeWeil.Money.payLeft 100000000 _ q5 _ q4
                                                    (@HeckeWeil.Money.payLeaf 0 100000000 q4)))
                                                  have q24 := HeckeWeil.Money.payRight _ _ _
                                                    (HeckeWeil.Money.scale 6930999930690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 99999999
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 9999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 1 q21 _ q20 q6 (@HeckeWeil.Money.payLeft 1 q7 _ _ q6 (@HeckeWeil.Money.payLeaf 100000000 1 q6)))
                                                  let q25 := q20 + (HeckeWeil.Money.scale 100000001 q6 + HeckeWeil.Money.scale 199999998 (Real.log (Real.exp
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                                                  let q26 := HeckeWeil.Money.scale 6930999930690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 99999999
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 9999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q25
                                                  have q27 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q2)
                                                  have q28 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.rpQ _ 0 99999999 q27)
                                                  have q29 := HeckeWeil.Money.payLe _ _ _ _ _ _ q23 (HeckeWeil.Money.payScale 1 1 q22 q26 q6 q24) q28
                                                  have q30 := HeckeWeil.Money.stepLL _ _ _ q15 (HeckeWeil.Money.stepLL _ _ _ q19 q29)
                                                  let q31 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 99999999
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 9999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q25
                                                  have q32 := HeckeWeil.Money.payScale 999999990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6931 q31 q26 1
                                                    (@HeckeWeil.Money.payLeft 6930999930690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q25 _
                                                    (@HeckeWeil.Money.payLeft 6930999930690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ _ _
                                                    (@HeckeWeil.Money.payLeaf 0 6930999930690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
                                                  have q33 := HeckeWeil.Money.payLeaf 9999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 9999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have q34 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 99999999
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q33
                                                  have q35 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q34
                                                  have q36 := HeckeWeil.Money.payScale 999999990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q31
                                                    (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 99999999
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 19999999800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q25) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q25 _ q35)
                                                  have q37 := HeckeWeil.Money.payLt _ _ _ _ _ _ q32 q36 HeckeWeil.Money.LogConst.lower
                                                  have q38 := HeckeWeil.Money.payScale 999999990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q31
                                                    (HeckeWeil.Money.scale 6931999930680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 99999999
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 9999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q25) 1
                                                    (@HeckeWeil.Money.payLeft 6931999930680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q25 _
                                                    (@HeckeWeil.Money.payLeft 6931999930680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ _ _
                                                    (@HeckeWeil.Money.payLeaf 0 6931999930680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
                                                  have q39 := HeckeWeil.Money.payLt _ _ _ _ _ _ q36 q38 HeckeWeil.Money.LogConst.upper
                                                  have q40 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 99999999 (Real.log (Real.exp
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 100000001 99999999 q6)
                                                  have q41 := HeckeWeil.Money.payRight _ _ _
                                                    (HeckeWeil.Money.scale 6931999930680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 99999999
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 9999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ q20 _ q40)
                                                  have q42 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                  have q43 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                    (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                    (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                  have q44 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q43
                                                  have q45 := HeckeWeil.Money.NormLemma.tr _ _ _ q44 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                  have q46 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q45
                                                  have q47 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q46) (HeckeWeil.Money.NormLemma.rr q2)
                                                  have q48 := HeckeWeil.Money.Translate.yes _ _ q47 (Param.t_big u.base)
                                                  have q49 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) q48
                                                  have q50 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 99999999 _ q25 _ _ (@HeckeWeil.Money.payRight 99999999 _ _ q20 _
                                                    (@HeckeWeil.Money.payRight 99999999 _ _ _ _ q16))) q41 q49
                                                  have q51 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 99999999 (Real.log (Real.exp
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 100000000 100000000 q6)
                                                  have q52 := HeckeWeil.Money.payRight _ _ _
                                                    (HeckeWeil.Money.scale 6931999930680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 99999999
                                                    (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 9999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                                    (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ q20 _ q51)
                                                  let q54 : ℝ := Nat.cast u.Y
                                                  have q59 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 1 1 q3)
                                                  let q60 := HeckeWeil.Money.scale 1 q2
                                                  let q61 := HeckeWeil.Money.scale 6932 1 + HeckeWeil.Money.scale 0 q54
                                                  have q62 := HeckeWeil.Money.payRight _ _ _ q61 _ (HeckeWeil.Money.payRight _ _ _ q60 _ q59)
                                                  let q64 := HeckeWeil.Money.scale 1 1 + HeckeWeil.Money.scale 0 q54
                                                  let q65 := HeckeWeil.Money.scale 2 q3
                                                  let q66 := q60 + (q65 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                  let q67 := q64 + q66
                                                  have q68 := HeckeWeil.Money.payScale 1 6931 q67 (q61 + q66) 1 (@HeckeWeil.Money.payLeft 6931 _ q61 _ _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 6931 _)))
                                                  have q69 := HeckeWeil.Money.payLeaf 10000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have q70 := HeckeWeil.Money.payRight _ _ _ q60 _ (HeckeWeil.Money.payRight _ _ _ q65 _ q69)
                                                  have q71 := HeckeWeil.Money.payScale 1 10000 q67 (q64 + (q60 + (q65 + HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payRight _ _ _ q64 _ q70)
                                                  have q73 := HeckeWeil.Money.payScale 1 6932 q67 (HeckeWeil.Money.scale 6933 1 + HeckeWeil.Money.scale 0 q54 + q66) 1 (@HeckeWeil.Money.payLeft 6932 q64 _ q66 _
                                                    (@HeckeWeil.Money.payLeft 6932 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 6932 _)))
                                                  have q74 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ q66 q61 q2 (@HeckeWeil.Money.payLeft 1 _ q60 _ q2 (@HeckeWeil.Money.payLeaf 0 1 q2)))
                                                    (@HeckeWeil.Money.payLeft 1 q61 _ q66 _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 6932 1 _)))
                                                  have q76 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q2) _ q59
                                                  let q77 := HeckeWeil.Money.scale 6932 1 + HeckeWeil.Money.scale 1 q54
                                                  have q78 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q3 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 1 q2)
                                                  have q83 := fun (q53 : q54 ≤ q3) (q55 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q56 : HeckeWeil.Money.scale 10000 (Real.log
                                                    (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q57 : q2 + 1 ≤ q54) => have q63 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ q54
                                                    (@HeckeWeil.Money.payRight 1 _ _ _ q54 (@HeckeWeil.Money.payLeaf 0 1 q54))) q62 q53 :); have q72 := (HeckeWeil.Money.stepLT _ _ _ q63 (HeckeWeil.Money.payLt _ _ _ _ _ _ q68 q71 q55) :);
                                                    have q75 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q74 (@HeckeWeil.Money.payLeft 1 q61 _ _ q54 (@HeckeWeil.Money.payRight 1 _ _ _ q54 (@HeckeWeil.Money.payLeaf 0 1 q54))) q57 :);
                                                    have q82 := (fun (q58 : q3 < q2) => have q79 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q77 _ q76) (HeckeWeil.Money.payRight _ _ _ q77 _ q78) q58 :);
                                                    have q80 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q71 q73 q56) (HeckeWeil.Money.stepLT _ _ _ q75 q79) :); (HeckeWeil.Money.crash _
                                                    (HeckeWeil.Money.stepTT _ _ _ q72 q80) :) :); (HeckeWeil.Money.refuteLt _ _ q82 :)
                                                  have q84 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 8)
                                                  have q85 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 7)
                                                  have q86 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 7
                                                  have q87 := HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
                                                  have q88 := HeckeWeil.Money.NormLemma.tr _ _ _ q85 (HeckeWeil.Money.NormLemma.tr _ _ _ q86 q87)
                                                  have q89 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 8) q88
                                                  have q90 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q89) (HeckeWeil.Money.NormLemma.qp_inv 99999999 0)
                                                  have q91 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q90
                                                  have q92 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 99999999)
                                                  have q93 := HeckeWeil.Money.NormLemma.tr _ _ _ q84 (HeckeWeil.Money.NormLemma.tr _ _ _ q91 q92)
                                                  have q94 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 8) q93
                                                  have q95 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q94
                                                  have q96 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q54) q95
                                                  have q97 := HeckeWeil.Money.Translate.yes _ _ q96 (y_small u)
                                                  have q98 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q54) (HeckeWeil.Money.NormLemma.rr q2)
                                                  have q106 := fun (q1 : ¬u.Y ≤ t u) => have q99 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q98 q1) :); have q100 := (HeckeWeil.Money.Translate.n_gap _ _ _ _
                                                    (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.rr q54) q99 :);
                                                    have q101 := (HeckeWeil.Money.protectCut _ q83 q97 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper q100 :); have q102 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
                                                    (HeckeWeil.Money.Bridge.right q2) _ _ _ (HeckeWeil.Money.Bridge.right q3) (@HeckeWeil.Money.stepTL _ _ q2 (@Real.exp_pos _) q48) q101 :);
                                                    have q103 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q52 (@HeckeWeil.Money.payRight 100000000 _ q8 _ q4 (@HeckeWeil.Money.payLeft 100000000 q20 q5 _ q4
                                                    (@HeckeWeil.Money.payLeaf 0 100000000 q4))) q102 :); have q104 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTT _ _ _ q37 q39) (HeckeWeil.Money.stepLL _ _ _ q50 q103) :);
                                                    (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q30 q104) :)
                                                  exact Classical.byContradiction q106)) tendsto_Y

lemma tendsto_base : Tendsto base (largeV g₀) large :=
  tendsto_comap_iff.mpr tendsto_t

lemma tendsto_big : Tendsto big (largeV g₀) large :=
  tendsto_comap_iff.mpr (tendsto_atTop_mono (fun u =>
    show u.t ≤ u.t * (1 + u.dim) from Nat.le_mul_of_pos_right _ (by omega)) tendsto_t)

lemma eventually_dim : ∀ᶠ u in largeV g₀, u.dim = g₀ :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)

lemma tendsto_r : Tendsto r (largeV g₀) atTop := Param.tendsto_r.comp tendsto_base
lemma tendsto_X : Tendsto X (largeV g₀) atTop := Param.tendsto_X.comp tendsto_base
lemma tendsto_h : Tendsto h (largeV g₀) atTop := Param.tendsto_h.comp tendsto_base
lemma tendsto_L : Tendsto L (largeV g₀) atTop := Param.tendsto_L.comp tendsto_base
lemma tendsto_P : Tendsto P (largeV g₀) atTop := Param.tendsto_P.comp tendsto_big

lemma realize {p : ParamV → Prop} (hd : 0 < g₀) (h : ∀ᶠ u in largeV g₀, p u) :
    ∀ᶠ i in atTop, ∃ u : ParamV, u.i = i ∧ u.dim = g₀ ∧ p u := by
  have eY : ∀ᶠ y : ℕ in atTop, Real.exp 1e100 ≤ y :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  rw [largeV, eventually_inf_principal, eventually_comap] at h
  obtain ⟨y, hy, hyb, hyc⟩ :=
    (h.and (eY.and (eventually_ge_atTop (stepsAux g₀)))).exists
  have hbow : ∀ᶠ i : ℕ in atTop,
      Real.exp 1e100 ≤ ((i * g₀ : ℕ) : ℝ) ∧
      (y : ℝ) ≤ ((i * g₀ : ℕ) : ℝ) ^ (1e-8 : ℝ) := by
    filter_upwards [eY, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((y : ℝ) ^ 100000000))] with i hib hiy
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := HeckeWeil.Money.payLeaf 6930999930690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 999999990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have q3 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 99999999 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q2
     let q4 := Real.log (Nat.cast g₀ * Nat.cast i)
     let q5 := HeckeWeil.Money.scale 1 q4
     let q6 := HeckeWeil.Money.scale 9999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 1
       (Real.log 1) + q5)
     let q7 := Real.log (Nat.cast g₀)
     let q8 := HeckeWeil.Money.scale 1 q7
     let q9 := Real.log (Nat.cast i)
     let q10 := HeckeWeil.Money.scale 1 q9
     let q11 := q8 + q10
     let q12 := Real.log (Nat.cast y ^ 100000000)
     let q13 := HeckeWeil.Money.scale 1 q12
     let q14 := Real.log (Nat.cast y)
     let q15 := q13 + HeckeWeil.Money.scale 100000000 q14
     let q16 := HeckeWeil.Money.scale 100000000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q15
     let q17 := q11 + q16
     have q18 := HeckeWeil.Money.payLeft _ _ _ q17 _ (HeckeWeil.Money.payLeft _ _ _ q6 _ q3)
     let q19 := HeckeWeil.Money.scale 6930999930690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 99999999
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q6
     let q20 := q19 + q17
     let q21 := HeckeWeil.Money.scale 6931999930680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 99999999
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q6
     have q22 := HeckeWeil.Money.payScale 99999999 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q20 (q21 + q17) 1 q18
     have q23 := HeckeWeil.Money.payLeaf 99999999 99999999 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q24 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6930999930690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) _ q23
     have q25 := HeckeWeil.Money.payLeft _ _ _ q17 _ (HeckeWeil.Money.payLeft _ _ _ q6 _ q24)
     have q26 := HeckeWeil.Money.payScale 99999999 1 q20 (HeckeWeil.Money.scale 6930999930690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 199999998
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q6 + q17)
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q25
     have q27 := HeckeWeil.Money.payLe _ _ _ _ _ _ q22 q26 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     have q28 := HeckeWeil.Money.payRight _ _ _ q19 _ (@HeckeWeil.Money.payRight 99999999 q16 _ q11 _ (@HeckeWeil.Money.payLeft 99999999 _ _ q15 _ (@HeckeWeil.Money.payLeaf 100000000 99999999 _)))
     have q29 := HeckeWeil.Money.payLe _ _ _ _ _ _ q25 q28 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
     have q30 := HeckeWeil.Money.payRight _ _ _ q13 _ (HeckeWeil.Money.payLeaf 0 100000000 q14)
     have q31 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 199999999 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q30
     have q32 := HeckeWeil.Money.payRight _ _ _ q19 _ (HeckeWeil.Money.payRight _ _ _ q11 _ q31)
     let q33 := q13 + HeckeWeil.Money.scale 0 q14
     have q34 := HeckeWeil.Money.payScale 1 100000000 (q19 + (q11 + (HeckeWeil.Money.scale 199999999 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q33))) (q19 + (q11 + (HeckeWeil.Money.scale 199999999 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q15))) q14 q32
     have q35 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q14) _ (HeckeWeil.Money.payLeaf 1 1 q12)
     have q36 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 199999999 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q35
     have q37 := HeckeWeil.Money.payRight _ _ _ q19 _ (HeckeWeil.Money.payRight _ _ _ q11 _ q36)
     have q38 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog (Nat.cast y) 100000000)
     have q39 := HeckeWeil.Money.payLeft _ _ _ q5 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log 1))
     have q40 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q39
     have q41 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6930999930690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 99999999
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q40
     let q42 := HeckeWeil.Money.scale 2 q12
     let q43 := q42 + HeckeWeil.Money.scale 0 q14
     let q44 := HeckeWeil.Money.scale 199999999 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q43
     have q45 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1 _) (HeckeWeil.Money.payLeft _ _ _ (q11 + q44) _ q41) (HeckeWeil.Money.flipEq _ _ Real.log_one)
     have q46 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q9) _ (HeckeWeil.Money.payLeaf 0 1 q7)
     let q47 := HeckeWeil.Money.scale 9999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 2
       (Real.log 1) + q5)
     let q48 := HeckeWeil.Money.scale 6930999930690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 99999999
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q47
     have q49 := HeckeWeil.Money.payRight _ _ _ q48 _ (HeckeWeil.Money.payLeft _ _ _ q44 _ q46)
     have q50 := HeckeWeil.Money.payRight _ _ _ q48 _ (@HeckeWeil.Money.payLeft 1 _ q11 q44 q9 (@HeckeWeil.Money.payRight 1 _ q10 q8 q9 (@HeckeWeil.Money.payLeaf 0 1 q9)))
     have q51 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 1 1 q4)
     have q52 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q51
     have q53 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6930999930690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 99999999
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q52
     let q54 := HeckeWeil.Money.scale 0 q7 + HeckeWeil.Money.scale 0 q9
     let q55 := q54 + q44
     have q56 := HeckeWeil.Money.Translate.n_lt _ _ _ _ HeckeWeil.Money.Translate.nzero (HeckeWeil.Money.NormLemma.rr (Nat.cast g₀))
     have q57 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q58 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have q59 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q58
     have q60 := HeckeWeil.Money.NormLemma.tr _ _ _ q59 (@HeckeWeil.Money.NormLemma.ti1' _)
     have q61 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q60
     have q62 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q61) (HeckeWeil.Money.NormLemma.rr (Nat.cast i))
     have q63 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (HeckeWeil.Money.Translate.yes _ _ q62 hib)
     have q64 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.Translate.yes _ _ q56 hd) q63
     have q65 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q64)
     have q66 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q49 q50) (HeckeWeil.Money.payLeft _ _ _ q55 _ q53) q65
     have q67 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q34 q37 q38) (HeckeWeil.Money.stepLL _ _ _ q45 q66)
     have q68 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q27 q29) q67
     have q69 := HeckeWeil.Money.payLeaf 0 6930999930690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have q70 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 99999999 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q69
     let q71 := HeckeWeil.Money.scale 2 (Real.log 1) + HeckeWeil.Money.scale 2 q4
     let q72 := HeckeWeil.Money.scale 9999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q71
     have q73 := HeckeWeil.Money.payLeft _ _ _ q55 _ (HeckeWeil.Money.payLeft _ _ _ q72 _ q70)
     let q74 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 99999999 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q72 + q55
     have q75 := HeckeWeil.Money.payScale 999999990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6931 q74
       (HeckeWeil.Money.scale 6930999930690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 99999999
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q72 + q55) 1 q73
     have q76 := HeckeWeil.Money.payLeaf 9999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 9999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q77 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 99999999
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q71 _ q76)
     have q78 := HeckeWeil.Money.payScale 999999990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q74 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 99999999
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 19999999800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q71) + q55) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q55 _ q77)
     have q79 := HeckeWeil.Money.payLt _ _ _ _ _ _ q75 q78 HeckeWeil.Money.LogConst.lower
     have q80 := HeckeWeil.Money.payLeaf 0 6931999930680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have q81 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 99999999 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q80
     have q82 := HeckeWeil.Money.payLeft _ _ _ q55 _ (HeckeWeil.Money.payLeft _ _ _ q72 _ q81)
     let q83 := HeckeWeil.Money.scale 6931999930680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 99999999
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q72
     have q84 := HeckeWeil.Money.payScale 999999990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q74 (q83 + q55) 1 q82
     have q85 := HeckeWeil.Money.payLt _ _ _ _ _ _ q78 q84 HeckeWeil.Money.LogConst.upper
     have q86 := HeckeWeil.Money.payRight _ _ _ q83 _ (@HeckeWeil.Money.payRight 100000000 _ q44 q54 _ (@HeckeWeil.Money.payLeft 100000000 _ _ q43 _ (@HeckeWeil.Money.payLeaf 99999999 100000000 _)))
     have q87 := HeckeWeil.Money.payRight _ _ _ q42 _ (HeckeWeil.Money.payLeaf 0 100000000 q14)
     have q88 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 99999999 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q87
     have q89 := HeckeWeil.Money.payRight _ _ _ q83 _ (HeckeWeil.Money.payRight _ _ _ q54 _ q88)
     have q90 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q61) (@HeckeWeil.Money.NormLemma.rr _)) hyb)
     have q91 := HeckeWeil.Money.stepTL _ _ _ q85 (HeckeWeil.Money.payLe _ _ _ _ _ _ q86 q89 q90)
     have q92 := HeckeWeil.Money.payLeaf 99999999 1 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q93 := HeckeWeil.Money.payLeft _ _ _ (q42 + HeckeWeil.Money.scale 100000000 q14) _ q92
     let q94 := HeckeWeil.Money.scale 6931999930680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 99999999
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q47
     have q95 := HeckeWeil.Money.payRight _ _ _ q94 _ (HeckeWeil.Money.payRight _ _ _ q54 _ q93)
     have q99 := HeckeWeil.Money.payRight _ _ _ q94 _ (@HeckeWeil.Money.payRight 1 q16 _ q54 q12 (@HeckeWeil.Money.payRight 1 q15 _ _ q12 (@HeckeWeil.Money.payLeft 1 q13 q42 _ q12 (HeckeWeil.Money.payLeaf 1 1 q12))))
     have q100 := HeckeWeil.Money.payRight _ _ _ q94 _ (@HeckeWeil.Money.payLeft 1 q54 _ q16 q9 (@HeckeWeil.Money.payRight 1 _ q10 _ q9 (@HeckeWeil.Money.payLeaf 0 1 q9)))
     have q101 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q61) (@HeckeWeil.Money.NormLemma.rr _)) hyb)
     have q102 := HeckeWeil.Money.Translate.rpowN (Nat.cast y) 100000000
     have q103 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast y)) (HeckeWeil.Money.NormLemma.qp_nat 99999999)
     have q104 := HeckeWeil.Money.NormLemma.rpnat (Nat.cast y) 99999999
     have q105 := HeckeWeil.Money.NormLemma.tr _ _ _ q102 (HeckeWeil.Money.NormLemma.tr _ _ _ q103 q104)
     have q106 := HeckeWeil.Money.Translate.r_le _ _ _ _ q105 (HeckeWeil.Money.NormLemma.rr (Nat.cast i))
     have q107 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100000000 q101) (HeckeWeil.Money.Translate.yes _ _ q106 hiy)
     have q108 := HeckeWeil.Money.Translate.nWhole _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast g₀))
     have q109 := HeckeWeil.Money.Translate.unitP _ q108 (HeckeWeil.Money.Translate.yes _ _ q56 hd)
     have q110 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.right (Nat.cast g₀)) HeckeWeil.Money.DB.onePos q109
     have q111 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q21 q94 _ _ (@HeckeWeil.Money.payRight 1 q6 q47 _ _ q40)) (@HeckeWeil.Money.payRight 1 _ q17 q21 q7 (@HeckeWeil.Money.payLeft 1 _ q11 q16 q7
       (@HeckeWeil.Money.payLeft 1 _ q8 q10 q7 (HeckeWeil.Money.payLeaf 0 1 q7)))) q110
     have q112 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q99 q100 q107) q111
     have q115 := fun (q1 : ¬Real.exp (OfScientific.ofScientific 1 false 100) ≤ Nat.cast (i * g₀)) => have q96 := (HeckeWeil.Money.Translate.no _ _ (@HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q61)
       (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.nmul i g₀) (@HeckeWeil.Money.NormLemma.ticomm _ _))) q1 :); have q97 := (HeckeWeil.Money.DB.logPosLt _ _ q64 (HeckeWeil.Money.refuteLe _ _ q96) :);
       have q98 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ q83 _ q4 (@HeckeWeil.Money.payRight 1 q47 q72 _ q4 q52)) q95 q97 :); have q113 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q79 q91)
       (HeckeWeil.Money.stepTL _ _ _ q98 q112) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q68 q113) :)
     let q117 := q5 + q8
     let q118 := HeckeWeil.Money.scale 1 (Real.log 1) + q117
     let q119 := Real.log ((Nat.cast g₀ * Nat.cast i) ^ HeckeWeil.Money.NormLemma.qp 0 99999999)
     let q120 := q10 + HeckeWeil.Money.scale 100000000 q119
     let q121 := q120 + q15
     have q122 := HeckeWeil.Money.payScale 1 100000000 (q118 + (q120 + q33)) (q118 + q121) q14 (@HeckeWeil.Money.payRight 100000000 _ _ _ q14 (@HeckeWeil.Money.payRight 100000000 q33 q15 _ q14 q30))
     have q123 := HeckeWeil.Money.payRight _ _ _ q118 _ (HeckeWeil.Money.payRight _ _ _ q120 _ q35)
     have q124 := HeckeWeil.Money.payLeft _ _ _ q8 _ (HeckeWeil.Money.payLeaf 0 1 q4)
     have q125 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log 1)) _ q124
     let q126 := q120 + q43
     let q127 := HeckeWeil.Money.scale 2 (Real.log 1) + (HeckeWeil.Money.scale 0 q4 + q8)
     let q128 := q127 + q126
     have q129 := HeckeWeil.Money.payScale 1 1 q128 (HeckeWeil.Money.scale 2 (Real.log 1) + q117 + q126) q4 (HeckeWeil.Money.payLeft _ _ _ q126 _ q125)
     have q130 := HeckeWeil.Money.payRight _ _ _ q127 _ (@HeckeWeil.Money.payLeft 100000000 q120 _ q43 q119 (@HeckeWeil.Money.payRight 100000000 _ _ q10 q119 (@HeckeWeil.Money.payLeaf 100000000 100000000 q119)))
     let q131 := HeckeWeil.Money.scale 200000000 q119
     have q132 := HeckeWeil.Money.payScale 1 100000000 q128 (q127 + (q10 + q131 + q43)) q119 q130
     have q133 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast i) (Nat.cast g₀)
     have q134 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.nmul i g₀) q133
     have q135 := HeckeWeil.Money.DB.rpQ _ 0 99999999 (HeckeWeil.Money.Translate.nn _ _ q134)
     have q136 := HeckeWeil.Money.payLe _ _ _ _ _ _ q129 q132 (HeckeWeil.Money.flipEq _ _ q135)
     have q137 := HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ _ _ (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 q118 _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ q117 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log 1))))
       (HeckeWeil.Money.flipEq _ _ Real.log_one)) q136
     have q138 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q122 q123 q38) q137
     have q139 := HeckeWeil.Money.payRight _ _ _ q127 _ (@HeckeWeil.Money.payLeft 1 _ _ q43 q9 (@HeckeWeil.Money.payLeft 1 _ q10 q131 q9 (@HeckeWeil.Money.payLeaf 0 1 q9)))
     have q140 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ q127 _ q7 (@HeckeWeil.Money.payRight 1 _ _ _ q7 (@HeckeWeil.Money.payRight 1 _ q8 _ q7 (HeckeWeil.Money.payLeaf 0 1 q7)))) q139
     have q141 := HeckeWeil.Money.payLe _ _ _ _ _ _ q140 (@HeckeWeil.Money.payLeft 1 _ _ _ q4 (@HeckeWeil.Money.payRight 1 _ _ _ q4 (@HeckeWeil.Money.payLeft 1 _ q5 _ q4 (HeckeWeil.Money.payLeaf 0 1 q4)))) q65
     let q142 := HeckeWeil.Money.scale 2 (Real.log 1) + (q5 + HeckeWeil.Money.scale 0 q7)
     have q143 := HeckeWeil.Money.payRight _ _ _ q142 _ (@HeckeWeil.Money.payLeft 1 _ _ q33 q9 (@HeckeWeil.Money.payLeft 1 _ q10 q131 q9 (@HeckeWeil.Money.payLeaf 0 1 q9)))
     have q144 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ q12 (@HeckeWeil.Money.payRight 1 q33 q43 _ q12 q35)) q143 q107
     have q145 := HeckeWeil.Money.payRight _ _ _ q142 _ (@HeckeWeil.Money.payLeft 100000000 q120 _ q33 q119 (@HeckeWeil.Money.payRight 100000000 _ q131 q10 q119 (@HeckeWeil.Money.payLeaf 100000000 100000000 q119)))
     have q146 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 99999999) q64
     have q147 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 8)
     have q148 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 7)
     have q149 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 7
     have q150 := HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
     have q151 := HeckeWeil.Money.NormLemma.tr _ _ _ q148 (HeckeWeil.Money.NormLemma.tr _ _ _ q149 q150)
     have q152 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 8) q151
     have q153 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q152) (HeckeWeil.Money.NormLemma.qp_inv 99999999 0)
     have q154 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q153
     have q155 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 99999999)
     have q156 := HeckeWeil.Money.NormLemma.tr _ _ _ q147 (HeckeWeil.Money.NormLemma.tr _ _ _ q154 q155)
     have q157 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 8) q156
     have q158 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q134 q157
     have q159 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast y)) q158
     have q162 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ q142 q121 _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (HeckeWeil.Money.payLeaf 1 1 (Real.log 1)))) (@HeckeWeil.Money.payLeft 1 _ q118 q121 q7
       (@HeckeWeil.Money.payRight 1 _ q117 _ q7 (@HeckeWeil.Money.payRight 1 _ q8 q5 q7 (HeckeWeil.Money.payLeaf 0 1 q7)))) q110
     have q165 := fun (q116 : @Not (@LE.le ℝ _ (Nat.cast y) (@HPow.hPow ℝ ℝ ℝ _ (Nat.cast (i * g₀)) (OfScientific.ofScientific 1 true 8)))) => have q160 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q159 q116) :);
       have q161 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q145 (@HeckeWeil.Money.payRight 100000000 _ q121 q142 q14 (@HeckeWeil.Money.payRight 100000000 q33 q15 q120 q14 q30)) (HeckeWeil.Money.DB.logPosLt _ _ q146 q160) :);
       have q163 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q141 q144) (HeckeWeil.Money.stepTL _ _ _ q161 q162) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q138 q163) :)
     exact And.intro (Classical.byContradiction q115) (Classical.byContradiction q165))
  filter_upwards [hbow] with i hi
  let u : ParamV := ⟨⟨_, hi.1⟩, g₀, y, i, hd, rfl, hyb, hi.2, hyc⟩
  exact ⟨u, rfl, rfl, hy u rfl rfl⟩

end ParamV
end OAI.NumberTheory.ShaFiniteness
