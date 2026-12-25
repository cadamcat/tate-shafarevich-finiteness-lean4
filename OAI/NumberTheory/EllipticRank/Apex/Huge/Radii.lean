-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.Huge.Tiles

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Gate Housing

namespace Huge

variable (e : Dial)

variable {e}

theorem rad_le {p : Mom (I e)} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, |p i| ≤ r) :
    radius p ≤ e.s⁻¹ * r := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (inv_nonneg.mpr e.s_pos.le) hr)
  rw [radius_sq,mul_pow]
  calc
    _ ≤ ∑ _i : Option (I e), r^2 := Finset.sum_le_sum fun i _ =>
      sq_le_sq.mpr ((h i).trans (le_abs_self _))
    _ = dim (I e) * r^2 := by simp [dim]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by (set_option backward.isDefEq.respectTransparency false in
                                             have q16 := fun (q1 : ¬Nat.cast (dim (I e)) ≤ e.s⁻¹ ^ 2) => have q2 : ((e.s⁻¹ ^ 2) : ℝ) < (Nat.cast (dim (I e))) := ((not_le.mp q1) :);
                                               have q3 : ((e.s⁻¹ ^ 2) : ℝ) < (Nat.cast (dim (I e))) := ((not_le.mp q1) :); have q4 : ((e.s⁻¹ ^ 2) : ℝ) < (Nat.cast (dim (I e))) := ((not_le.mp q1) :);
                                               have q5 : ((Nat.cast (dim (I e)) + 1) : ℝ) ≤ (e.s⁻¹) := ((dim_le e) :); have q6 : ((e.s⁻¹ ^ 2) : ℝ) < (Nat.cast (dim (I e))) := ((not_le.mp q1) :);
                                               have q7 : ((e.s⁻¹ ^ 2) : ℝ) < (Nat.cast (dim (I e))) := ((not_le.mp q1) :); have q8 : ((Nat.cast (dim (I e)) + 1) : ℝ) ≤ (e.s⁻¹) := ((dim_le e) :);
                                               have q9 : ((e.s⁻¹ ^ 2) : ℝ) < (Nat.cast (dim (I e))) := ((not_le.mp q1) :); have q10 : ((Nat.cast (dim (I e)) + 1) : ℝ) ≤ (e.s⁻¹) := ((dim_le e) :);
                                               have q11 : ((e.s⁻¹ ^ 2) : ℝ) < (Nat.cast (dim (I e))) := ((not_le.mp q1) :); have q12 : ((Nat.cast (dim (I e)) + 1) : ℝ) ≤ (e.s⁻¹) := ((dim_le e) :);
                                               have q13 : ((Nat.cast (dim (I e)) + 1) : ℝ) ≤ (e.s⁻¹) := ((dim_le e) :); have q14 : ((Nat.cast (dim (I e)) + 1) : ℝ) ≤ (e.s⁻¹) := ((dim_le e) :);
                                               (lt_irrefl _ (by linear_combination (mul_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr q2) (mul_self_nonneg (e.s⁻¹))) (add_pos_of_pos_of_nonneg (sub_pos.mpr q3) (mul_self_nonneg
                                                                  (e.s⁻¹)))) + (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (sub_pos.mpr q4) (mul_self_nonneg (e.s⁻¹)))) (sub_nonneg.mpr q5)) + 2 * q6 + (mul_pos (add_pos_of_pos_of_nonneg
                                                                  (add_pos (by norm_num : (0 : ℝ) < 1) (add_pos_of_pos_of_nonneg (sub_pos.mpr q7) (mul_self_nonneg (e.s⁻¹)))) (sub_nonneg.mpr q8)) (add_pos_of_pos_of_nonneg (add_pos
                                                                  (by norm_num : (0 : ℝ) < 1) (add_pos_of_pos_of_nonneg (sub_pos.mpr q9) (mul_self_nonneg (e.s⁻¹)))) (sub_nonneg.mpr q10))) + (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg
                                                                  (add_pos (by norm_num : (0 : ℝ) < 1) (add_pos_of_pos_of_nonneg (sub_pos.mpr q11) (mul_self_nonneg (e.s⁻¹)))) (sub_nonneg.mpr q12)))
                                                                  (sub_nonneg.mpr q13)) + q14 : (0 : ℝ) < 0) :)
                                             exact Classical.byContradiction q16)) (sq_nonneg _)

/-- Slightly inflated radius at a slope. Used with tile and destination
centers for `Rx`, `Ry` respectively. -/
def over (c : Slope (I e)) := (1 + e.s^50) * radius (dir c)

theorem one_over (c : Slope (I e)) : 1 ≤ over c := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @one_le_radius_dir (I e) (instFintypeSum (Fin e.d) Tag) c
   have q6 := fun (q1 : ¬1 ≤ over c) => have q3 : (1 : ℝ) ≤ (radius (dir c)) := (q2 :); have q4 : (((1 + e.s ^ 50) * radius (dir c)) : ℝ) < 1 := ((not_le.mp q1) :);
     (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (mul_self_nonneg (e.s ^ 25)))) (sub_nonneg.mpr q3)) + q4 + (mul_self_nonneg (e.s ^ 25)) : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q6)

theorem over_pos (c : Slope (I e)) : 0 < over c := zero_lt_one.trans_le (one_over _)

def Close (c : Slope (I e)) (p : Mom (I e)) :=
  ∀ i, |p i - dir c i| ≤ e.s^60 * radius (dir c)

set_option maxHeartbeats 4000000 in
theorem near {c : Slope (I e)} {p} (h : Close c p) :
    radius p ∈ Set.Icc ((1-e.s^40)*over c) (over c) := by
  have diff : |radius p - radius (dir c)| ≤ e.s^50 * radius (dir c) := by
    have a : |radius p - radius (dir c)| ≤ radius (p - dir c) := abs_norm_sub_norm_le _ _
    refine (a.trans (rad_le (mul_nonneg (pow_nonneg e.s_pos.le _) (radius_nonneg _)) h)).trans ?_
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := e.s
     let q3 := q2⁻¹
     let q4 := radius (dir c)
     let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q7 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
     let q8 := RankCircuits.Cash.Proof.pre q2 50 q7
     let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
     let q10 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q9) 1 RankCircuits.Cash.Proof.eps
     let q11 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10
     let q12 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
     let q13 := RankCircuits.Cash.Proof.pre q2 60 (RankCircuits.Cash.Proof.pre q4 1 q12)
     let q14 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13
     let q15 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q14) 1 RankCircuits.Cash.Proof.eps
     let q16 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q15
     have q17 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q14
     have q18 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q9
     have q20 := RankCircuits.Cash.Proof.preL q2 _ _ _ 50 (@RankCircuits.Cash.Proof.epsL ℝ q6 q7)
     have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
     let q23 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 50 RankCircuits.Cash.Proof.eps)
     have q24 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
     have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 25 25 q24) rfl
     let q27 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 25 RankCircuits.Cash.Proof.eps)
     have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 24 1 q24) rfl
     let q30 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 24 RankCircuits.Cash.Proof.eps)
     have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 12 12 q24) rfl
     let q33 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 12 RankCircuits.Cash.Proof.eps)
     have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 6 q24) rfl
     let q36 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 6 RankCircuits.Cash.Proof.eps)
     have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q24) rfl
     have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q24) rfl
     have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q24) rfl
     have q42 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
       (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (ssmall e))
     have q44 := fun (q40 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q41 1 1 _
       (RankCircuits.Cash.L.packD _ _ q42) (RankCircuits.Cash.L.packD _ _ q42) q40 rfl
     have q46 := fun (q38 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 3 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q39 _ 1 _
       (RankCircuits.Cash.L.refute _ _ q44) (RankCircuits.Cash.L.packD _ _ q42) q38 rfl
     have q48 := fun (q35 : RankCircuits.Cash.L.D q36 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q37 _ _ _ (RankCircuits.Cash.L.refute _ _ q46) (RankCircuits.Cash.L.refute _ _ q46) q35 rfl
     have q50 := fun (q32 : RankCircuits.Cash.L.D q33 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q34 _ _ _ (RankCircuits.Cash.L.refute _ _ q48) (RankCircuits.Cash.L.refute _ _ q48) q32 rfl
     have q52 := fun (q29 : RankCircuits.Cash.L.D q30 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q31 _ _ _ (RankCircuits.Cash.L.refute _ _ q50) (RankCircuits.Cash.L.refute _ _ q50) q29 rfl
     have q54 := fun (q26 : RankCircuits.Cash.L.D q27 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ 1 _ (RankCircuits.Cash.L.refute _ _ q52) (RankCircuits.Cash.L.packD _ _ q42) q26 rfl
     have q56 := fun (q22 : RankCircuits.Cash.L.D q23 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q25 _ _ _ (RankCircuits.Cash.L.refute _ _ q54) (RankCircuits.Cash.L.refute _ _ q54) q22 rfl
     let q58 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
     have q59 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q58
     have q60 := @RankCircuits.Cash.L.linkOne ℝ q6 RankCircuits.Cash.L.Rules.realLaw
     have q61 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q62 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q61 (@RankCircuits.Cash.Proof.azl ℝ q6 q58)
     have q63 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl
     have q64 := @one_le_radius_dir (I e) (instFintypeSum (Fin e.d) Tag) c
     have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q66 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q65
     have q67 := @RankCircuits.Cash.Proof.ajs ℝ q6 q58 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q68 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q66 q67
     have q69 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q68 q64
     have q70 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q71 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
     have q72 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q61 q70 q71
     have q73 := RankCircuits.Cash.L.negD _ _ 5 q72 (RankCircuits.Cash.L.packD _ _ q69)
     have q74 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q75 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q65 q74 q71
     have q77 := fun (q57 : RankCircuits.Cash.L.D q58 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q59 q60 q62 (@RankCircuits.Cash.Proof.azr ℝ _ _) _ 1 5 _ q57 (RankCircuits.Cash.L.packD _ _ q63)
       (RankCircuits.Cash.L.negD _ _ 6 q75 q73) (@RankCircuits.Cash.L.topD ℝ _ _) rfl
     have q79 := fun (q19 : RankCircuits.Cash.L.D q9 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q21 _ _ _ (RankCircuits.Cash.L.refute _ _ q56) (RankCircuits.Cash.L.refute _ _ q77) q19 rfl
     have q80 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q41)
       (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q39
     have q81 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q80 q37
     have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 1 q24) rfl
     have q83 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q81 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q82
     have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 7 7 q24) rfl
     have q85 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q83 q84
     have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 14 1 q24) rfl
     have q87 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q85 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q86
     have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 15 15 q24) rfl
     have q89 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q87 q88
     have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 30 30 q24) rfl
     have q91 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q89 q90
     have q92 := RankCircuits.Cash.Proof.preL q2 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q6 q7)
     have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
     have q94 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q91 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q93
     have q95 := RankCircuits.Cash.Proof.preR q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q12)
     have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 60 q95) (@Eq.refl Bool true)
     have q97 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q94 q96
     have q98 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q2 24 q30 _ q27 (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 12 q33 q30 (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 6 q36 q33 q81 q34) q31)
       (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q28) q25
     have q99 := @RankCircuits.Cash.Proof.normMul ℝ _ (q2 ^ 50) q4 q23 q58 q9 q98 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q21
     have q100 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q101 := @RankCircuits.Cash.Proof.normNeg ℝ _ (q2 ^ 50 * q4) q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q99 q100
     have q102 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q97 q101 (@RankCircuits.Cash.Proof.ajs ℝ _ q14 _)
     have q104 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q105 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q106 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q14 q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q104 q105 q71
     have q108 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q109 := @RankCircuits.Cash.Proof.both ℝ _ q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q14 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q100 q108 q71
     have q110 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q104 (@RankCircuits.Cash.Proof.azl ℝ q6 q14)
     have q111 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q112 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15
     have q113 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q111 (@RankCircuits.Cash.Proof.azl ℝ q6 q112)
     have q114 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q116 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q114 q115 q71
     let q120 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10
     let q122 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 30 RankCircuits.Cash.Proof.eps)
     have q123 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q122
     let q124 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 60 RankCircuits.Cash.Proof.eps)
     have q125 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q124
     let q126 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q122) 1 RankCircuits.Cash.Proof.eps
     have q127 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q126 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q128 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q126 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q129 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q124) 1 RankCircuits.Cash.Proof.eps
     let q130 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q129
     have q131 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q128 (@RankCircuits.Cash.Proof.azr ℝ q6 q130)
     have q132 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q123 q125 q90 q127 q131
     have q133 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q132)
     have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q129) (@Eq.refl Bool true)
     have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q126) (@Eq.refl Bool true)
     have q136 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q129) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q126)
     have q137 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q134 q135 q136
     let q138 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 15 RankCircuits.Cash.Proof.eps)
     have q139 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q138
     let q140 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q138) 1 RankCircuits.Cash.Proof.eps
     have q141 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q140 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q142 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q140 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q143 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q126)
     have q144 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q142 q143
     have q145 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q139 q123 q88 q141 q144
     have q146 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q145)
     have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q126) rfl
     have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q140) (@Eq.refl Bool true)
     have q149 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q126) (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q140)
     have q150 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q147 q148 q149
     have q151 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q133 q137) (RankCircuits.Cash.Proof.heqMul _ _ _ q146 q150) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q126 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q152 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
     have q153 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q154 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
     have q155 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q156 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q154 q155
     have q157 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q153 q156)
     have q158 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q159 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q154 q158 q71
     have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q24 rfl
     have q161 := @RankCircuits.Cash.Proof.epsR ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     have q162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q161 rfl
     have q163 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q160 q162 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q164 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q152 q163 (RankCircuits.Cash.L.negD _ _ 1 q159 q157)
     have q165 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
       (⟨50000000, 0, 34657358⟩) rfl
     have q166 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q65 q165 q71
     have q167 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre
       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q166 q164)
     have q168 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨3847542254966092374351, 0, 446424999999⟩) rfl
     have q169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3847542254966092374351, 0, 446424999999⟩) (⟨0, 3847542254966092374351, 446424999999⟩) q24 rfl
     have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨3847542254966092374351, 0, 446424999999⟩) (⟨222033205413378, 0, 17856⟩) q161 rfl
     have q171 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q169 q170 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q172 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q167 q168 q171
     let q174 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q58) 1 RankCircuits.Cash.Proof.eps
     let q175 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q174
     let q176 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 60 q7)
     let q177 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q176) 1 RankCircuits.Cash.Proof.eps
     let q178 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q177
     let q179 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q175 q130) q178
     have q180 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q176
     have q181 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q174 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q182 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q129 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q183 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q174
     have q184 := @RankCircuits.Cash.Proof.both ℝ _ q183 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q129) q175 q130 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q181 q182 q71
     let q185 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q177
     have q186 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q184 (@RankCircuits.Cash.Proof.azl ℝ q6 q185)
     have q187 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q125 q59 q180 q93 (@RankCircuits.Cash.Proof.ajs ℝ q6 q130 q175) q186
     let q193 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 14 RankCircuits.Cash.Proof.eps)
     let q195 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 7 RankCircuits.Cash.Proof.eps)
     have q197 := fun (q194 : RankCircuits.Cash.L.D q195 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q82 _ 1 _ (RankCircuits.Cash.L.refute _ _ q48) (RankCircuits.Cash.L.packD _ _ q42) q194 rfl
     have q199 := fun (q192 : RankCircuits.Cash.L.D q193 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q84 _ _ _ (RankCircuits.Cash.L.refute _ _ q197) (RankCircuits.Cash.L.refute _ _ q197) q192 rfl
     have q201 := fun (q191 : RankCircuits.Cash.L.D q138 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q86 _ 1 _ (RankCircuits.Cash.L.refute _ _ q199) (RankCircuits.Cash.L.packD _ _ q42) q191 rfl
     have q203 := fun (q190 : RankCircuits.Cash.L.D q122 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q88 _ _ _ (RankCircuits.Cash.L.refute _ _ q201) (RankCircuits.Cash.L.refute _ _ q201) q190 rfl
     have q205 := fun (q189 : RankCircuits.Cash.L.D q124 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q90 _ _ _ (RankCircuits.Cash.L.refute _ _ q203) (RankCircuits.Cash.L.refute _ _ q203) q189 rfl
     have q207 := fun (q188 : RankCircuits.Cash.L.D q176 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q93 _ _ _ (RankCircuits.Cash.L.refute _ _ q205) (RankCircuits.Cash.L.refute _ _ q77) q188 rfl
     have q208 := @RankCircuits.Cash.L.weaken ℝ _ q176 1 3 rfl (RankCircuits.Cash.L.refute _ _ q207)
     have q209 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q177 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q210 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q174 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q211 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q129 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q212 := @RankCircuits.Cash.Proof.both ℝ _ q175 q130 q183 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q129) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q210 q211 q71
     have q213 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q212 q209 q71
     have q215 := fun (q173 : RankCircuits.Cash.L.D q179 3) => RankCircuits.Cash.L.orClash _ _ _ _ q187 q208 (RankCircuits.Cash.L.negD _ _ _ q213 q173)
     have q216 := @RankCircuits.Cash.L.unpackD ℝ q6 q179 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q215)
     have q217 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q172 q216 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q178 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q178)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     let q219 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q23) 1 RankCircuits.Cash.Proof.eps
     let q220 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q219
     let q221 := RankCircuits.Cash.Proof.node q175 (RankCircuits.Cash.Proof.node q120 q220)
     have q222 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q23
     have q223 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q219 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q224 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q219
     have q225 := @RankCircuits.Cash.Proof.left1 ℝ _ q11 q224 q220 RankCircuits.Cash.Proof.z q11 q223 (@RankCircuits.Cash.Proof.azr ℝ q6 q11)
     have q226 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q181 q225 (@RankCircuits.Cash.Proof.azl ℝ q6 q11)
     have q227 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q222 q59 q18 q21 (@RankCircuits.Cash.Proof.ajs ℝ q6 q220 q175) q226
     have q228 := @RankCircuits.Cash.L.weaken ℝ _ q9 1 3 rfl (RankCircuits.Cash.L.refute _ _ q79)
     have q229 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q219 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q230 := @RankCircuits.Cash.Proof.both ℝ _ q120 q220 q11 q224 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q111 q229 q71
     have q231 := @RankCircuits.Cash.Proof.both ℝ _ q175 (RankCircuits.Cash.Proof.node q120 q220) q183 (RankCircuits.Cash.Proof.node q11 q224) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q210 q230 q71
     have q233 := fun (q218 : RankCircuits.Cash.L.D q221 3) => RankCircuits.Cash.L.orClash _ _ _ _ q227 q228 (RankCircuits.Cash.L.negD _ _ _ q231 q218)
     have q234 := @RankCircuits.Cash.L.unpackD ℝ q6 q221 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q233)
     have q235 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q174) (@Eq.refl Bool true)
     have q236 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q10) rfl
     have q237 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q219) (@Eq.refl Bool true)
     have q238 := @RankCircuits.Cash.Proof.mulL ℝ _ q120 q220 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q11 q224 (RankCircuits.Cash.Proof.node q11 q224) q236 q237 (@RankCircuits.Cash.Proof.aj ℝ q6 q11 q224)
     have q239 := @RankCircuits.Cash.Proof.aj ℝ q6 q183 (RankCircuits.Cash.Proof.node q11 q224)
     have q240 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q235 q238 q239
     let q242 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q140
     let q243 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q193) 1 RankCircuits.Cash.Proof.eps
     let q244 := RankCircuits.Cash.Proof.pre (Real.log q2) 1 RankCircuits.Cash.Proof.eps
     let q245 := RankCircuits.Cash.Proof.node q242 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q243) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q244))
     have q246 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q193
     have q247 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Real.log q2)
     have q248 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q247
     let q249 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q243
     let q250 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q244
     have q251 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q243 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q252 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q244 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q253 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q251 q252 q71
     have q254 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q253 (@RankCircuits.Cash.Proof.azr ℝ q6 q242)
     have q255 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q246 q248 q139 q86 (@RankCircuits.Cash.Proof.aj ℝ q6 q249 q250) q254
     have q256 := @RankCircuits.Cash.L.weaken ℝ _ q138 1 3 rfl (RankCircuits.Cash.L.refute _ _ q201)
     have q258 := fun (q241 : RankCircuits.Cash.L.D q245 3) => RankCircuits.Cash.L.orClash _ _ _ _ q255 q256 q241
     have q259 := @RankCircuits.Cash.L.unpackD ℝ q6 q245 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q258)
     have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q140) rfl
     have q261 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q243) rfl
     have q262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q244) rfl
     have q263 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q261 q262 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q264 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q140
     let q265 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q243
     let q266 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q244
     have q267 := @RankCircuits.Cash.Proof.aj ℝ q6 q264 (RankCircuits.Cash.Proof.node q265 q266)
     have q268 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q260 q263 q267
     have q269 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q27
     let q270 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q27) 1 RankCircuits.Cash.Proof.eps
     have q271 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q270 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q272 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q270 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q273 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q270
     have q274 := @RankCircuits.Cash.Proof.left1 ℝ _ q220 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q270) q273 RankCircuits.Cash.Proof.z q220 q272 (@RankCircuits.Cash.Proof.azr ℝ q6 q220)
     have q275 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q269 q222 q25 q271 q274
     have q276 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q275)
     have q277 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q259 q268) q276 (@RankCircuits.Cash.Proof.both ℝ _ q264 _ q220 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q264 q220)
       (@RankCircuits.Cash.Proof.left1 ℝ _ q265 q266 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q266 _) (@RankCircuits.Cash.Proof.aj ℝ _ q265 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q278 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q33
     have q279 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q30
     let q280 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q33) 1 RankCircuits.Cash.Proof.eps
     have q281 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q280 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q282 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q280 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q283 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q30) 1 RankCircuits.Cash.Proof.eps
     let q284 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q283
     have q285 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q282 (@RankCircuits.Cash.Proof.azr ℝ q6 q284)
     have q286 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q278 q279 q31 q281 q285
     have q287 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q286)
     have q288 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q283) (@Eq.refl Bool true)
     have q289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q280) (@Eq.refl Bool true)
     let q290 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q283
     let q291 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q280
     have q292 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q288 q289 (@RankCircuits.Cash.Proof.aj ℝ q6 q290 q291)
     have q293 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q277 (RankCircuits.Cash.Proof.heqMul _ _ _ q287 q292) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q290 q291 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q290)
       (@RankCircuits.Cash.Proof.ajs ℝ _ _ q291) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q294 := @RankCircuits.Cash.Proof.right1 ℝ _ q264 q220 q224 RankCircuits.Cash.Proof.z q264 q223 (@RankCircuits.Cash.Proof.azr ℝ q6 q264)
     let q295 := RankCircuits.Cash.Proof.node q264 q290
     have q296 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.node q264 q220) q290 q224 q264 q295 q294 (@RankCircuits.Cash.Proof.aj ℝ q6 q264 q290)
     have q297 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q296 (@RankCircuits.Cash.Proof.aj ℝ q6 q11 q295)
     let q298 := RankCircuits.Cash.Proof.node q11 q295
     have q299 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q297 (@RankCircuits.Cash.Proof.aj ℝ q6 q183 q298)
     let q300 := RankCircuits.Cash.Proof.node q291 (RankCircuits.Cash.Proof.node q265 (RankCircuits.Cash.Proof.node q266 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q270)))
     have q301 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q183 q298) q300
     have q302 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q299 q301
     have q303 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q234 q240) q293 q302
     have q304 := @RankCircuits.Cash.Proof.left0 ℝ _ q175 q130 q183 RankCircuits.Cash.Proof.z q130 q210 (@RankCircuits.Cash.Proof.azl ℝ q6 q130)
     have q305 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 3847542254966092374351, 446424999999⟩ RankCircuits.Cash.Proof.eps) q130
     have q306 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q304 q305
     let q307 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨222033205413378, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q178
     let q308 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 3847542254966092374351, 446424999999⟩ RankCircuits.Cash.Proof.eps) q130
     let q309 := RankCircuits.Cash.Proof.node q307 q298
     have q310 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q306 (@RankCircuits.Cash.Proof.aj ℝ q6 q307 q298) (@RankCircuits.Cash.Proof.aj ℝ q6 q308 q309)
     have q311 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q308 q309) q300
     have q312 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q310 q311
     have q313 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q217 q303 q312
     have q314 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q140 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q315 := @RankCircuits.Cash.Proof.right0 ℝ _ q264 q290 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q140) RankCircuits.Cash.Proof.z q290 q314 (@RankCircuits.Cash.Proof.azl ℝ q6 q290)
     have q316 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q315 (@RankCircuits.Cash.Proof.aj ℝ q6 q11 q290)
     let q317 := RankCircuits.Cash.Proof.node q11 q290
     have q318 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q316 (@RankCircuits.Cash.Proof.aj ℝ q6 q307 q317)
     have q319 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 3847542254966092374351, 446424999999⟩ RankCircuits.Cash.Proof.eps)
     have q320 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q182 q319
     let q321 := RankCircuits.Cash.Proof.node q307 q317
     have q322 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 3847542254966092374351, 446424999999⟩ RankCircuits.Cash.Proof.eps) q321
     have q323 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q320 q318 q322
     have q324 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 3847542254966092374351, 446424999999⟩ RankCircuits.Cash.Proof.eps) q321) q300
     have q325 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q323 q324
     have q326 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q151 q313 q325
     have q327 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl
     have q328 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q36
     let q329 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q36) 1 RankCircuits.Cash.Proof.eps
     have q330 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q329 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q331 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q329 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q332 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q280)
     have q333 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q331 q332
     have q334 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q328 q278 q34 q330 q333
     have q335 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q280 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q336 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q329) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q280) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q329) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q280) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q331 q335 q71
     have q337 := RankCircuits.Cash.L.negD _ _ 4 q336 (RankCircuits.Cash.L.packD _ _ q334)
     have q338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q329) (@Eq.refl Bool true)
     have q339 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q280) rfl
     let q340 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q329
     let q341 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q280
     have q342 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q338 q339 (@RankCircuits.Cash.Proof.aj ℝ q6 q340 q341)
     have q343 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q327 q342 q337
     have q344 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q340 q341) RankCircuits.Cash.Proof.Kind.eq q343
     have q345 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q329) rfl
     have q346 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q280) rfl
     let q347 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q280
     have q348 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q329) q347
     have q349 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q345 q346 q348
     let q351 := RankCircuits.Cash.Proof.pre (Real.log q3) 1 RankCircuits.Cash.Proof.eps
     let q352 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q351
     let q353 := RankCircuits.Cash.Proof.node q185 (RankCircuits.Cash.Proof.node q16 q352)
     have q354 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Real.log q3)
     have q355 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q354
     have q356 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q351 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q357 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q351
     have q358 := @RankCircuits.Cash.Proof.left1 ℝ _ q112 q357 q352 RankCircuits.Cash.Proof.z q112 q356 (@RankCircuits.Cash.Proof.azr ℝ q6 q112)
     have q359 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q209 q358 (@RankCircuits.Cash.Proof.azl ℝ q6 q112)
     have q360 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q355 q180 q17 q96 (@RankCircuits.Cash.Proof.ajs ℝ q6 q352 q185) q359
     have q363 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q6 q2)
     let q369 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
     have q370 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q369 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q371 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q370
     have q372 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q369)
     have q373 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q371 q372
     have q376 := fun (q368 : q2 ≤ 0) => have q374 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q373 q368 :); have q375 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q374)
       (@RankCircuits.Cash.L.negD ℝ _ _ _ 1 q370 (RankCircuits.Cash.L.packD _ _ q42)) :); (RankCircuits.Cash.L.botD _ q375 :)
     have q377 := fun (q362 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12) 6) => have q367 := (fun (q364 : 0 < q2⁻¹) => have q365 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _
       (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q2 q2 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3))
       (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q71) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q364 :); have q366 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q365) q362 :);
       (RankCircuits.Cash.L.botD _ q366 :) :); (Or.elim (And.left (And.right q363)) q367 q376 :)
     have q379 := fun (q361 : RankCircuits.Cash.L.D q14 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q96 _ _ _ (RankCircuits.Cash.L.refute _ _ q377) (RankCircuits.Cash.L.refute _ _ q207) q361 rfl
     have q380 := @RankCircuits.Cash.L.weaken ℝ _ q14 1 3 rfl (RankCircuits.Cash.L.refute _ _ q379)
     have q381 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q177 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q382 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q351 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q383 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q115 q382 q71
     have q384 := @RankCircuits.Cash.Proof.both ℝ _ q185 (RankCircuits.Cash.Proof.node q16 q352) q178 (RankCircuits.Cash.Proof.node q112 q357) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q381 q383 q71
     have q386 := fun (q350 : RankCircuits.Cash.L.D q353 3) => RankCircuits.Cash.L.orClash _ _ _ _ q360 q380 (RankCircuits.Cash.L.negD _ _ _ q384 q350)
     have q387 := @RankCircuits.Cash.L.unpackD ℝ q6 q353 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q386)
     have q388 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q344 q349) q387 (@RankCircuits.Cash.Proof.both ℝ _ _ q347 q185 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q185)
       (@RankCircuits.Cash.Proof.right0 ℝ _ q16 q352 q347 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q347 q16) (@RankCircuits.Cash.Proof.aj ℝ _ _ q352)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     let q390 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q195) 1 RankCircuits.Cash.Proof.eps
     let q391 := RankCircuits.Cash.Proof.node q340 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q390) q250)
     have q392 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q195
     have q393 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q329 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q394 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q390
     have q395 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q252 (@RankCircuits.Cash.Proof.azr ℝ q6 q394)
     have q396 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q393 q395 (@RankCircuits.Cash.Proof.azl ℝ q6 q394)
     have q397 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q328 q248 q392 q82 (@RankCircuits.Cash.Proof.aj ℝ q6 q340 q250) q396
     have q398 := @RankCircuits.Cash.L.weaken ℝ _ q195 1 3 rfl (RankCircuits.Cash.L.refute _ _ q197)
     have q399 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q329 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q400 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q390 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q401 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q244 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q402 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q400 q401 q71
     have q403 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q399 q402 q71
     have q405 := fun (q389 : RankCircuits.Cash.L.D q391 3) => RankCircuits.Cash.L.orClash _ _ _ _ q397 q398 (RankCircuits.Cash.L.negD _ _ _ q403 q389)
     have q406 := @RankCircuits.Cash.L.unpackD ℝ q6 q391 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q405)
     have q407 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q329) rfl
     have q408 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q390) rfl
     have q409 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q244) rfl
     have q410 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q408 q409 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q411 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q329
     let q412 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q244
     have q413 := @RankCircuits.Cash.Proof.aj ℝ q6 q411 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q390) q412)
     have q414 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q407 q410 q413
     have q415 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q390 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q416 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q390 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q417 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q390) q249 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q390) RankCircuits.Cash.Proof.z q249 q416 (@RankCircuits.Cash.Proof.azl ℝ q6 q249)
     have q418 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q392 q246 q84 q415 q417
     have q419 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q243 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q420 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q416 q419 q71
     have q421 := RankCircuits.Cash.L.negD _ _ 4 q420 (RankCircuits.Cash.L.packD _ _ q418)
     have q422 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q390) rfl
     have q423 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q243) rfl
     have q424 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q422 q423 (@RankCircuits.Cash.Proof.aj ℝ _ q394 _)
     have q425 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q327 q424 q421
     have q426 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q394 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q243)) RankCircuits.Cash.Proof.Kind.eq q425
     have q427 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q390) rfl
     have q428 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q243) rfl
     have q429 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q427 q428 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q430 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q390 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
     let q431 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q243
     have q432 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q430 (@RankCircuits.Cash.Proof.azl ℝ q6 q431)
     have q433 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q432 (@RankCircuits.Cash.Proof.aj ℝ q6 q431 q412)
     have q434 := @RankCircuits.Cash.Proof.aj ℝ q6 q411 (RankCircuits.Cash.Proof.node q431 q412)
     have q435 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q433 q434
     have q436 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q406 q414) (RankCircuits.Cash.Proof.heqMul _ _ _ q426 q429) q435
     have q437 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 248775⟩) rfl
     have q438 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q439 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl
     have q440 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨15625, 0, 0⟩) rfl
     have q441 := @RankCircuits.Cash.Proof.epsL ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     have q442 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q441 rfl
     have q443 := @RankCircuits.Cash.Proof.epsL ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     have q444 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q443 (@Eq.refl Bool true)
     have q445 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 248776, 0⟩)
       (⟨248776, 0, 0⟩) rfl
     have q446 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q447 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q445 q446
     have q448 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q153 q438 q439 q440 q442 q444 q447 (@Eq.refl Bool true)
     have q449 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨17857, 0, 0⟩)
       (⟨0, 17857, 0⟩) rfl
     have q450 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q445 q449 q71
     have q451 := RankCircuits.Cash.L.negD _ _ 1 q450 (RankCircuits.Cash.L.packD _ _ q448)
     have q452 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 248775⟩) (⟨1, 0, 0⟩) q161 rfl
     have q453 := @RankCircuits.Cash.Proof.epsR ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     have q454 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 17857, 0⟩) (⟨1, 0, 248775⟩) (⟨0, 17857, 248775⟩) q453 (@Eq.refl Bool true)
     have q455 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q456 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q452 q454 q455
     have q457 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q437 q456 q451
     have q458 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 17857, 248775⟩)
       (⟨17857, 0, 248775⟩) rfl
     have q459 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q158 q458 q71
     have q460 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q459 q457)
     have q461 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨2238984, 0, 17856⟩) rfl
     have q462 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2238984, 0, 17856⟩) (⟨0, 2238984, 17856⟩) q161 rfl
     have q463 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 248775⟩) (⟨2238984, 0, 17856⟩) (⟨9, 0, 0⟩) q453 rfl
     have q464 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 2238984, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨9, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q465 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q462 q463 q464
     have q466 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q460 q461 q465
     have q467 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q436 q466 (@RankCircuits.Cash.Proof.both ℝ _ q411 _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q411 _)
       (@RankCircuits.Cash.Proof.left0 ℝ _ q431 q412 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q431 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q412)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q468 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
     have q469 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q470 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
     have q471 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q469 q470
     have q472 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q153 q471)
     have q473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q24 rfl
     have q474 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q161 rfl
     have q475 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q473 q474 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q476 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q468 q475 q472
     have q477 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre
       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q476
     have q478 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3847542254966092374351, 0, 446424999999⟩) (⟨3847542254966092374351, 0, 446424999999⟩) q24 rfl
     have q479 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨3847542254966092374351, 0, 446424999999⟩) (⟨0, 222033202210116, 17856⟩) q161 rfl
     have q480 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q478 q479 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q481 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q477 q168 q480
     have q482 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q2))
     have q483 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ q357 _ (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q250 _ q247 q401)
       (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q352 q357 q354 q382) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q357)) q482
     have q484 := RankCircuits.Cash.L.negD _ _ 4 (@RankCircuits.Cash.Proof.both ℝ _ q357 _ q352 q250 _ _ _ q356 q252 q71) (RankCircuits.Cash.L.packD _ _ q483)
     have q485 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q352 q250) RankCircuits.Cash.Proof.Kind.eq q484
     have q486 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q351) rfl
     have q487 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q244) rfl
     have q488 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q486 q487 (@RankCircuits.Cash.Proof.aj ℝ _ q357 _)
     have q490 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl
     have q491 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q24 rfl
     have q492 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
       (⟨6, 0, 0⟩) rfl
     have q493 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl
     have q494 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q24 rfl
     have q495 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
       (⟨3, 0, 0⟩) rfl
     have q496 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q24 rfl
     have q497 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
       (⟨2, 0, 0⟩) rfl
     have q498 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q153 q153 q439 q439 q496 q497
     have q499 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q498 q153 q493 q439 q494 q495
     have q500 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q499 q499 q490 q490 q491 q492
     have q501 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨64, 0, 0⟩) rfl
     have q502 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q24 rfl
     have q503 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q500 q438 q501 q440 q502 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q504 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 999999⟩) rfl
     have q505 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1000000, 0, 0⟩) rfl
     have q506 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
     have q507 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
     have q508 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q509 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q507 q508 q71
     have q510 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q60 q503 q504 q505 q506 q509
     have q511 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q24 rfl
     have q512 := @RankCircuits.Cash.L.topD ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q513 := RankCircuits.Cash.L.posScaleD _ _ _ _ q504 q511 q512
     have q514 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
     have q515 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q24 rfl
     have q516 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 1000000) q515
     have q517 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q516 q511
     have q518 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 1 1000000) q517
     have q519 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q518 q371 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q520 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q519 (And.right (ssmall e))
     have q521 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q369) rfl
     have q522 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q506 q521 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q523 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q505 q522 (RankCircuits.Cash.L.packD _ _ q520)
     have q524 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q369 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
     have q525 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q65 q524 q71
     have q526 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q24 rfl
     have q527 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q369) rfl
     have q528 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q526 q527 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q529 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q504 q528 (RankCircuits.Cash.L.negD _ _ _ q525 q523)
     have q530 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨6, 0, 0⟩) rfl
     have q531 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q161 rfl
     have q532 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q244) rfl
     have q533 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) q453 rfl
     have q534 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q250
     have q535 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q533 q532 q534
     have q536 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q250)
     have q537 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q531 q535 q536
     have q539 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
     have q540 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q369)
     have q541 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q539 q540
     have q542 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
     have q543 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q544 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q543 (@RankCircuits.Cash.Proof.azl ℝ q6 q250)
     have q545 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q542 q544 (@RankCircuits.Cash.Proof.azl ℝ q6 q250)
     have q547 := fun (q489 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q244))) 1) => have q538 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q530 q537 q489 :);
       (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q248 q510 q541 q545 1 _ _ _ (RankCircuits.Cash.L.packD _ _ q42) q513 q529 q538 (@Eq.refl Bool true) :)
     have q548 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q244 (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
     have q549 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
     have q550 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q549 q548 q71
     have q551 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q158 q550 q71
     have q552 := RankCircuits.Cash.L.negD _ _ _ q551 (RankCircuits.Cash.L.refute _ _ q547)
     have q553 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ q244))) RankCircuits.Cash.Proof.Kind.ge q552
     have q554 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨54, 0, 0⟩) rfl
     have q555 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨54, 0, 0⟩) (⟨0, 54, 0⟩) q161 rfl
     have q556 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨54, 0, 0⟩) (⟨0, 9, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q244) rfl
     have q557 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨54, 0, 0⟩) (⟨0, 9, 0⟩) q453 rfl
     let q558 := RankCircuits.Cash.Proof.leaf ⟨0, 9, 0⟩ q244
     have q559 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 9, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q558
     have q560 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q557 q556 q559
     have q561 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 54, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 9, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q558)
     have q562 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q555 q560 q561
     have q563 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q553 q554 q562
     have q564 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q244 (⟨0, 1, 0⟩) (⟨0, 9, 0⟩) (⟨0, 10, 0⟩) rfl
     let q565 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q244
     have q566 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q564 (@RankCircuits.Cash.Proof.aj ℝ q6 q357 q565)
     let q567 := RankCircuits.Cash.Proof.node q357 q565
     have q568 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 9, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q567
     have q569 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q566 q568
     let q570 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 9, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q567
     have q571 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 54, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q570
     have q572 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q569 q571
     have q573 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q485 q488) q563 q572
     have q574 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 222033202210116, 17856⟩)
       (⟨0, 54, 0⟩) (⟨0, 222033203174394, 17856⟩) rfl
     have q575 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨3847542254966092374351, 0, 446424999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 222033203174394, 17856⟩ (RankCircuits.Cash.Proof.pre
       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q576 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q574 q575
     have q577 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨3847542254966092374351, 0, 446424999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 222033203174394, 17856⟩
       (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q570
     have q578 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q576 q577
     have q579 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q481 q573 q578
     let q581 := RankCircuits.Cash.Proof.node q284 (RankCircuits.Cash.Proof.node q250 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q270))
     have q582 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q283 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q583 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q270)
     have q584 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q252 q583
     have q585 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q582 q584 q583
     have q586 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q279 q248 q269 q28 (@RankCircuits.Cash.Proof.aj ℝ q6 q284 q250) q585
     have q587 := @RankCircuits.Cash.L.weaken ℝ _ q27 1 3 rfl (RankCircuits.Cash.L.refute _ _ q54)
     have q588 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q283 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q589 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q270 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q590 := @RankCircuits.Cash.Proof.both ℝ _ q250 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q270) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q244) (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 0⟩ q270) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q401 q589 q71
     have q591 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q588 q590 q71
     have q593 := fun (q580 : RankCircuits.Cash.L.D q581 3) => RankCircuits.Cash.L.orClash _ _ _ _ q586 q587 (RankCircuits.Cash.L.negD _ _ _ q591 q580)
     have q594 := @RankCircuits.Cash.L.unpackD ℝ q6 q581 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q593)
     have q595 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q283) rfl
     have q596 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q244) rfl
     have q597 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q270) (@Eq.refl Bool true)
     let q598 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q244
     have q599 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q596 q597 (@RankCircuits.Cash.Proof.aj ℝ q6 q598 q273)
     let q600 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q283
     have q601 := @RankCircuits.Cash.Proof.aj ℝ q6 q600 (RankCircuits.Cash.Proof.node q598 q273)
     have q602 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q595 q599 q601
     have q603 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q244 (⟨0, 10, 0⟩) (⟨0, 2, 0⟩) (⟨0, 12, 0⟩) rfl
     let q604 := RankCircuits.Cash.Proof.leaf ⟨0, 12, 0⟩ q244
     have q605 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q603 (@RankCircuits.Cash.Proof.aj ℝ q6 q357 q604)
     let q606 := RankCircuits.Cash.Proof.node q357 q604
     have q607 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q605 (@RankCircuits.Cash.Proof.aj ℝ q6 q606 q273)
     let q608 := RankCircuits.Cash.Proof.node q606 q273
     have q609 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 9, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q608
     have q610 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q607 q609
     have q611 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 222033203174394, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q600
     let q612 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 222033203174394, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q600
     have q613 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨3847542254966092374351, 0, 446424999999⟩ RankCircuits.Cash.Proof.eps) q612
     have q614 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q611 q613
     have q615 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨3847542254966092374351, 0, 446424999999⟩ RankCircuits.Cash.Proof.eps) q612) (RankCircuits.Cash.Proof.node
       (RankCircuits.Cash.Proof.leaf ⟨0, 9, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q608)
     have q616 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q614 q610 q615
     have q617 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q579 (RankCircuits.Cash.Proof.heqMul _ _ _ q594 q602) q616
     have q618 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 2238984, 17856⟩)
       (⟨0, 222033203174394, 17856⟩) (⟨0, 222033205413378, 17856⟩) rfl
     have q619 := @RankCircuits.Cash.Proof.aj ℝ q6 q411 (RankCircuits.Cash.Proof.leaf ⟨0, 222033205413378, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q620 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q618 q619
     let q621 := RankCircuits.Cash.Proof.node q411 (RankCircuits.Cash.Proof.leaf ⟨0, 222033205413378, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q622 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q620 (@RankCircuits.Cash.Proof.aj ℝ q6 q621 q600)
     have q623 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨3847542254966092374351, 0, 446424999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q621 q600)
     have q624 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q622 q623
     have q625 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨9, 0, 0⟩) (⟨0, 9, 0⟩) rfl
     have q626 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q625 (@RankCircuits.Cash.Proof.azr ℝ q6 q431)
     have q627 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q244 (⟨8, 0, 0⟩) (⟨0, 12, 0⟩) (⟨0, 4, 0⟩) rfl
     let q628 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q244
     have q629 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q627 (@RankCircuits.Cash.Proof.aj ℝ q6 q357 q628)
     let q630 := RankCircuits.Cash.Proof.node q357 q628
     have q631 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q629 (@RankCircuits.Cash.Proof.aj ℝ q6 q630 q273)
     have q632 := @RankCircuits.Cash.Proof.aj ℝ q6 q431 (RankCircuits.Cash.Proof.node q630 q273)
     have q633 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q626 q631 q632
     have q634 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q624 q633 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q635 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q467 q617 q634
     have q636 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q329 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
     have q637 := @RankCircuits.Cash.Proof.ajs ℝ q6 q185 (RankCircuits.Cash.Proof.leaf ⟨0, 222033205413378, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     let q638 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 222033205413378, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q185
     have q639 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q636 q637 (@RankCircuits.Cash.Proof.azl ℝ q6 q638)
     have q640 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q639 (@RankCircuits.Cash.Proof.aj ℝ q6 q638 q600)
     have q641 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨3847542254966092374351, 0, 446424999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q638 q600)
     have q642 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q640 q641
     have q643 := @RankCircuits.Cash.Proof.right0 ℝ _ q357 q628 q352 RankCircuits.Cash.Proof.z q628 q382 (@RankCircuits.Cash.Proof.azl ℝ q6 q628)
     let q644 := RankCircuits.Cash.Proof.node q628 q273
     have q645 := @RankCircuits.Cash.Proof.right0 ℝ _ q630 q273 q352 q628 q644 q643 (@RankCircuits.Cash.Proof.aj ℝ q6 q628 q273)
     have q646 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q645 (@RankCircuits.Cash.Proof.aj ℝ q6 q431 q644)
     have q647 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q347 q16) (RankCircuits.Cash.Proof.node q431 q644)
     have q648 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q646 q647
     have q649 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q642 q648 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q650 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q388 q635 q649
     have q651 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 3847542254966092374351, 446424999999⟩) (⟨3847542254966092374351, 0, 446424999999⟩) rfl
     have q652 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q283 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q653 := @RankCircuits.Cash.Proof.left1 ℝ _ q11 q290 q600 RankCircuits.Cash.Proof.z q11 q652 (@RankCircuits.Cash.Proof.azr ℝ q6 q11)
     have q654 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨222033205413378, 0, 17856⟩)
       (⟨0, 222033205413378, 17856⟩) rfl
     have q655 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q654 q209 q71
     have q656 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q655 q653 (@RankCircuits.Cash.Proof.azl ℝ q6 q11)
     have q657 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 3847542254966092374351, 446424999999⟩ RankCircuits.Cash.Proof.eps) q321 (RankCircuits.Cash.Proof.leaf
       ⟨3847542254966092374351, 0, 446424999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q638 q600) RankCircuits.Cash.Proof.z q11 q11 q651 q656 (@RankCircuits.Cash.Proof.azl ℝ q6 q11)
     have q658 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q280 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
     have q659 := @RankCircuits.Cash.Proof.right0 ℝ _ q347 q16 q291 RankCircuits.Cash.Proof.z q16 q658 (@RankCircuits.Cash.Proof.azl ℝ q6 q16)
     have q660 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q243 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q661 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q244 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q662 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q661 q272 q71
     have q663 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q660 q662 q71
     have q664 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q659 q663 (@RankCircuits.Cash.Proof.azr ℝ q6 q16)
     have q665 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q657 q664 (@RankCircuits.Cash.Proof.aj ℝ q6 q11 q16)
     have q666 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q326 q650 q665
     have q667 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q668 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q111 q667 q71
     have q670 := fun (q1 : ¬q3 * (q2 ^ 60 * q4) ≤ q2 ^ 50 * q4) => have q103 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q102 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q107 := (RankCircuits.Cash.L.negD _ _ 1 q106 (RankCircuits.Cash.L.packD _ _ q103) :); have q118 := (fun (q5 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q11 q16) 5) =>
       RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q17 q18 q110 q113 _ _ 1 6 (@RankCircuits.Cash.L.topD ℝ q6 q14) (RankCircuits.Cash.L.refute _ _ q79) (RankCircuits.Cash.L.negD _ _ 2 q109 q107) (RankCircuits.Cash.L.negD _ _ _ q116 q5)
       (@Eq.refl Bool true) :); have q119 := (RankCircuits.Cash.L.negD _ _ _ q116 (RankCircuits.Cash.L.refute _ _ q118) :); have q121 := (@RankCircuits.Cash.L.unpackD ℝ q6
       (RankCircuits.Cash.Proof.node q120 q112) RankCircuits.Cash.Proof.Kind.gt q119 :); have q669 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q121 q666 q668 :); (RankCircuits.Cash.Proof.hfalse q669 :)
     exact Classical.byContradiction q670)
  have t : 2 * e.s^50 ≤ e.s^40 := by (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      let q3 := e.s
                                      let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                      let q6 := RankCircuits.Cash.Proof.pre q3 40 RankCircuits.Cash.Proof.eps
                                      let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                      let q8 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps
                                      let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                      let q10 := RankCircuits.Cash.Proof.pre q3 50 RankCircuits.Cash.Proof.eps
                                      let q11 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q10
                                      let q12 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q11) 1 RankCircuits.Cash.Proof.eps
                                      let q13 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                      have q14 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q11
                                      have q15 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q7
                                      have q17 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                                      have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 20 20 q17) rfl
                                      let q20 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 20 RankCircuits.Cash.Proof.eps)
                                      have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 10 10 q17) rfl
                                      let q23 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 10 RankCircuits.Cash.Proof.eps)
                                      have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 5 5 q17) rfl
                                      let q26 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 5 RankCircuits.Cash.Proof.eps)
                                      have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 1 q17) rfl
                                      let q29 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 4 RankCircuits.Cash.Proof.eps)
                                      have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q17) rfl
                                      let q32 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps)
                                      have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q17) rfl
                                      have q34 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)
                                        (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (ssmall e))
                                      have q36 := fun (q31 : RankCircuits.Cash.L.D q32 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q33 1 1 _ (RankCircuits.Cash.L.packD _ _ q34) (RankCircuits.Cash.L.packD _ _ q34) q31 rfl
                                      have q38 := fun (q28 : RankCircuits.Cash.L.D q29 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q30 _ _ _ (RankCircuits.Cash.L.refute _ _ q36) (RankCircuits.Cash.L.refute _ _ q36) q28 rfl
                                      have q40 := fun (q25 : RankCircuits.Cash.L.D q26 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q27 _ 1 _ (RankCircuits.Cash.L.refute _ _ q38) (RankCircuits.Cash.L.packD _ _ q34) q25 rfl
                                      have q42 := fun (q22 : RankCircuits.Cash.L.D q23 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q24 _ _ _ (RankCircuits.Cash.L.refute _ _ q40) (RankCircuits.Cash.L.refute _ _ q40) q22 rfl
                                      have q44 := fun (q19 : RankCircuits.Cash.L.D q20 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q21 _ _ _ (RankCircuits.Cash.L.refute _ _ q42) (RankCircuits.Cash.L.refute _ _ q42) q19 rfl
                                      have q46 := fun (q16 : RankCircuits.Cash.L.D q7 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q18 _ _ _ (RankCircuits.Cash.L.refute _ _ q44) (RankCircuits.Cash.L.refute _ _ q44) q16 rfl
                                      have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q17) rfl
                                      have q48 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 1 _ q32 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q33)
                                        (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q47
                                      have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 3 q17) rfl
                                      have q50 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q48 q49
                                      have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 6 q17) rfl
                                      have q52 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q50 q51
                                      have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 12 12 q17) rfl
                                      have q54 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q52 q53
                                      have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 24 1 q17) rfl
                                      have q56 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q54 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q55
                                      have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 25 25 q17) rfl
                                      have q58 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q56 q57
                                      have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q10) rfl
                                      have q60 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) q58 q59
                                      have q61 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 1 _ q32 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _
                                        (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3)) q33) q30
                                      have q62 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q61 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q27
                                      have q63 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q62 q24
                                      have q64 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q63 q21
                                      have q65 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q64 q18
                                      have q66 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q67 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q60 (RankCircuits.Cash.Proof.normNeg _ _ _ q65 q66) (@RankCircuits.Cash.Proof.ajs ℝ _ q11 _)
                                      have q69 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q70 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q10 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                      have q71 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                                      have q72 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q69 q70 q71
                                      have q74 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q10 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q75 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q66 q74 q71
                                      have q76 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6) q11 q7 RankCircuits.Cash.Proof.z q11 q69 (@RankCircuits.Cash.Proof.azl ℝ q5 q11)
                                      have q77 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      let q78 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                      have q79 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q77 (@RankCircuits.Cash.Proof.azl ℝ q5 q78)
                                      have q80 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl
                                      have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q10) rfl
                                      have q82 := RankCircuits.Cash.L.posScaleD _ _ _ _ q80 q81 (@RankCircuits.Cash.L.topD ℝ _ _)
                                      have q83 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q84 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q85 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q83 q84 q71
                                      have q90 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                                      have q91 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                      have q92 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q93 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                      have q94 := RankCircuits.Cash.L.log2Upper _ _ q91 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q92 q93)
                                      have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q17 rfl
                                      have q96 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q96 rfl
                                      have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q95 q97 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q99 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q90 q98 (RankCircuits.Cash.L.packD _ _ q94)
                                      have q100 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                        (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q99
                                      have q101 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨8507196652027394041083, 0, 892849999999⟩) rfl
                                      have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8507196652027394041083, 0, 892849999999⟩) (⟨8507196652027394041083, 0, 892849999999⟩) q17 rfl
                                      have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨8507196652027394041083, 0, 892849999999⟩) (⟨0, 245465805091914, 17856⟩) q96 rfl
                                      have q104 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q102 q103 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q105 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q100 q101 q104
                                      have q106 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl
                                      let q107 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 25 RankCircuits.Cash.Proof.eps)
                                      have q108 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q107
                                      let q109 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                      have q110 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q109
                                      let q111 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q107) 1 RankCircuits.Cash.Proof.eps
                                      have q112 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q111 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q111 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      let q114 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q109) 1 RankCircuits.Cash.Proof.eps
                                      let q115 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q114
                                      have q116 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q113 (@RankCircuits.Cash.Proof.azl ℝ q5 q115)
                                      have q117 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q108 q110 q57 q112 q116
                                      have q118 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q119 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q113 q118 q71
                                      have q120 := RankCircuits.Cash.L.negD _ _ 4 q119 (RankCircuits.Cash.L.packD _ _ q117)
                                      have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q111) (@Eq.refl Bool true)
                                      have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q114) rfl
                                      let q123 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q111
                                      let q124 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q114
                                      have q125 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q121 q122 (@RankCircuits.Cash.Proof.aj ℝ q5 q123 q124)
                                      have q126 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q106 q125 q120
                                      have q127 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q123 q124) RankCircuits.Cash.Proof.Kind.eq q126
                                      have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q111) rfl
                                      have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q114) rfl
                                      let q130 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q111
                                      let q131 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q114
                                      have q132 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q128 q129 (@RankCircuits.Cash.Proof.aj ℝ q5 q130 q131)
                                      have q133 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 17856⟩) rfl
                                      have q134 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                      have q135 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨15625, 0, 0⟩) rfl
                                      have q136 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      have q137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q136 rfl
                                      have q138 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q138 (@Eq.refl Bool true)
                                      have q140 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                      have q141 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q142 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q140 q141
                                      have q143 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q91 q134 q80 q135 q137 q139 q142 (@Eq.refl Bool true)
                                      have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q96 rfl
                                      have q145 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q145 (@Eq.refl Bool true)
                                      have q147 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q148 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q146 q144 q147
                                      have q149 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q133 q148 (RankCircuits.Cash.L.packD _ _ q143)
                                      have q150 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q149
                                      have q151 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨10, 0, 0⟩) rfl
                                      have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨10, 0, 0⟩) (⟨0, 2487760, 17856⟩) q96 rfl
                                      have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) q145 rfl
                                      have q154 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 2487760, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q155 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q153 q152 q154
                                      have q156 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q150 q151 q155
                                      have q157 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q127 q132) q156 (@RankCircuits.Cash.Proof.both ℝ _ q130 q131 _ _ _ _ _
                                        (@RankCircuits.Cash.Proof.aj ℝ _ q130 _) (@RankCircuits.Cash.Proof.aj ℝ _ q131 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                      let q158 := RankCircuits.Cash.Proof.node q130 (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q159 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨8507196652027394041083, 0, 892849999999⟩ RankCircuits.Cash.Proof.eps) q158
                                      have q160 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 245465805091914, 17856⟩) (⟨0, 2487760, 17856⟩) (⟨0, 245465807579674, 17856⟩) rfl
                                      have q161 := @RankCircuits.Cash.Proof.aj ℝ q5 q131 (RankCircuits.Cash.Proof.leaf ⟨0, 245465807579674, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q162 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q160 q161
                                      have q163 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨8507196652027394041083, 0, 892849999999⟩ RankCircuits.Cash.Proof.eps) q158)
                                        (RankCircuits.Cash.Proof.node q131 (RankCircuits.Cash.Proof.leaf ⟨0, 245465807579674, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                      have q164 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q159 q162 q163
                                      have q165 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q105 q157 q164
                                      have q166 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q20
                                      let q167 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q20) 1 RankCircuits.Cash.Proof.eps
                                      have q168 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q167 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q169 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q167 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      let q170 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q167
                                      let q171 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q167
                                      have q172 := @RankCircuits.Cash.Proof.left1 ℝ _ q9 q170 q171 RankCircuits.Cash.Proof.z q9 q169 (@RankCircuits.Cash.Proof.azr ℝ q5 q9)
                                      have q173 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q166 q15 q18 q168 q172
                                      have q174 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q173)
                                      have q175 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q32
                                      have q176 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q29
                                      let q177 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q32) 1 RankCircuits.Cash.Proof.eps
                                      have q178 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q177 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q179 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q177 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      let q180 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q29) 1 RankCircuits.Cash.Proof.eps
                                      let q181 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q180
                                      have q182 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q179 (@RankCircuits.Cash.Proof.azr ℝ q5 q181)
                                      have q183 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q175 q176 q30 q178 q182
                                      have q184 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q183)
                                      have q185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q180) (@Eq.refl Bool true)
                                      have q186 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q177) (@Eq.refl Bool true)
                                      let q187 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q180
                                      let q188 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q177
                                      have q189 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q185 q186 (@RankCircuits.Cash.Proof.aj ℝ q5 q187 q188)
                                      have q190 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q174 (RankCircuits.Cash.Proof.heqMul _ _ _ q184 q189) (@RankCircuits.Cash.Proof.both ℝ _ q9 q170 q187 q188 _ _ _
                                        (@RankCircuits.Cash.Proof.aj ℝ _ q9 q187) (@RankCircuits.Cash.Proof.aj ℝ _ q170 q188) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                      let q192 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q115 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q13
                                      have q193 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q115
                                      have q194 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q114 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q195 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q194 q92 q71
                                      have q196 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q195 (@RankCircuits.Cash.Proof.azl ℝ q5 q78)
                                      have q197 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q91 q110 q14 q59 q193 q196
                                      let q201 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 24 RankCircuits.Cash.Proof.eps)
                                      let q203 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 12 RankCircuits.Cash.Proof.eps)
                                      let q205 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 6 RankCircuits.Cash.Proof.eps)
                                      let q207 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 3 RankCircuits.Cash.Proof.eps)
                                      have q209 := fun (q206 : RankCircuits.Cash.L.D q207 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q47 _ 1 _ (RankCircuits.Cash.L.refute _ _ q36) (RankCircuits.Cash.L.packD _ _ q34) q206 rfl
                                      have q211 := fun (q204 : RankCircuits.Cash.L.D q205 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q49 _ _ _ (RankCircuits.Cash.L.refute _ _ q209) (RankCircuits.Cash.L.refute _ _ q209) q204 rfl
                                      have q213 := fun (q202 : RankCircuits.Cash.L.D q203 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q51 _ _ _ (RankCircuits.Cash.L.refute _ _ q211) (RankCircuits.Cash.L.refute _ _ q211) q202 rfl
                                      have q215 := fun (q200 : RankCircuits.Cash.L.D q201 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q53 _ _ _ (RankCircuits.Cash.L.refute _ _ q213) (RankCircuits.Cash.L.refute _ _ q213) q200 rfl
                                      have q217 := fun (q199 : RankCircuits.Cash.L.D q107 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q55 _ 1 _ (RankCircuits.Cash.L.refute _ _ q215) (RankCircuits.Cash.L.packD _ _ q34) q199 rfl
                                      have q219 := fun (q198 : RankCircuits.Cash.L.D q109 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q57 _ _ _ (RankCircuits.Cash.L.refute _ _ q217) (RankCircuits.Cash.L.refute _ _ q217) q198 rfl
                                      have q220 := @RankCircuits.Cash.L.weaken ℝ _ q109 1 3 rfl (RankCircuits.Cash.L.refute _ _ q219)
                                      have q221 := RankCircuits.Cash.L.posScaleD _ _ _ _ q80 q81 q220
                                      have q222 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q223 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q118 q222 q71
                                      have q224 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q223 q84 q71
                                      have q226 := fun (q191 : RankCircuits.Cash.L.D q192 3) => RankCircuits.Cash.L.orClash _ _ _ _ q197 q221 (RankCircuits.Cash.L.negD _ _ _ q224 q191)
                                      have q227 := @RankCircuits.Cash.L.unpackD ℝ q5 q192 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q226)
                                      have q228 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                                      have q229 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                      have q230 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q231 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q229 q230
                                      have q232 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q91 q231)
                                      have q233 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q229 q222 q71
                                      have q234 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q17 rfl
                                      have q235 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q96 rfl
                                      have q236 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q234 q235 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q237 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q228 q236 (RankCircuits.Cash.L.negD _ _ 1 q233 q232)
                                      have q238 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q239 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                      have q240 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q238 q239 q71
                                      have q241 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                        (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                        (RankCircuits.Cash.L.negD _ _ _ q240 q237)
                                      have q242 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8507196652027394041083, 0, 892849999999⟩) (⟨0, 8507196652027394041083, 892849999999⟩) q17 rfl
                                      have q243 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨8507196652027394041083, 0, 892849999999⟩) (⟨245465808633237, 0, 17856⟩) q96 rfl
                                      have q244 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q242 q243 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q245 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q241 q101 q244
                                      have q246 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨1, 0, 0⟩) (⟨245465808633237, 0, 17856⟩) (⟨245465808651094, 0, 17856⟩) rfl
                                      have q247 := @RankCircuits.Cash.Proof.aj ℝ q5 q115 (RankCircuits.Cash.Proof.leaf ⟨245465808651094, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q248 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q246 q247
                                      let q249 := RankCircuits.Cash.Proof.node q115 (RankCircuits.Cash.Proof.leaf ⟨245465808651094, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q250 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 8507196652027394041083, 892849999999⟩ RankCircuits.Cash.Proof.eps) q249
                                      have q251 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q248 q250
                                      have q252 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 8507196652027394041083, 892849999999⟩ RankCircuits.Cash.Proof.eps) q249) q13
                                      have q253 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q251 q252
                                      have q254 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q227 q245 q253
                                      let q256 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q201) 1 RankCircuits.Cash.Proof.eps
                                      let q257 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                      let q258 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q257
                                      let q259 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q258) 1 RankCircuits.Cash.Proof.eps
                                      let q260 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q259
                                      let q261 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q123 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q256)) q260
                                      have q262 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q201
                                      have q263 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q258
                                      let q264 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q256
                                      let q265 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q259
                                      have q266 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q259 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q267 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q256 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q268 := @RankCircuits.Cash.Proof.left1 ℝ _ q123 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q256) q264 RankCircuits.Cash.Proof.z q123 q267 (@RankCircuits.Cash.Proof.azr ℝ q5 q123)
                                      have q269 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q268 q266 (@RankCircuits.Cash.Proof.azr ℝ q5 q123)
                                      have q270 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q262 q263 q108 q55 (@RankCircuits.Cash.Proof.aj ℝ q5 q264 q265) q269
                                      have q271 := @RankCircuits.Cash.L.weaken ℝ _ q107 1 3 rfl (RankCircuits.Cash.L.refute _ _ q217)
                                      have q273 := fun (q255 : RankCircuits.Cash.L.D q261 3) => RankCircuits.Cash.L.orClash _ _ _ _ q270 q271 q255
                                      have q274 := @RankCircuits.Cash.L.unpackD ℝ q5 q261 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q273)
                                      have q275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q259) rfl
                                      have q276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q111) rfl
                                      have q277 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q256) (@Eq.refl Bool true)
                                      let q278 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q111
                                      let q279 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q256
                                      have q280 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q276 q277 (@RankCircuits.Cash.Proof.aj ℝ q5 q278 q279)
                                      let q281 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q259
                                      have q282 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q278 q279) q281
                                      have q283 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q280 q275 q282
                                      have q284 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q205
                                      have q285 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q203
                                      let q286 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q205) 1 RankCircuits.Cash.Proof.eps
                                      have q287 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q286 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q288 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q286 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      let q289 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q203) 1 RankCircuits.Cash.Proof.eps
                                      have q290 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q289)
                                      have q291 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q288 q290
                                      have q292 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q284 q285 q51 q287 q291
                                      have q293 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q289 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q294 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q286) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q289) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q286)
                                        (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q289) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q288 q293 q71
                                      have q295 := RankCircuits.Cash.L.negD _ _ 4 q294 (RankCircuits.Cash.L.packD _ _ q292)
                                      have q296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q286) (@Eq.refl Bool true)
                                      have q297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q289) (@Eq.refl Bool true)
                                      let q298 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q286
                                      let q299 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q289
                                      have q300 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q296 q297 (@RankCircuits.Cash.Proof.aj ℝ q5 q298 q299)
                                      have q301 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q106 q300 q295
                                      have q302 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q298 q299) RankCircuits.Cash.Proof.Kind.eq q301
                                      have q303 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q286) rfl
                                      have q304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q289) rfl
                                      let q305 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q286
                                      let q306 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q289
                                      have q307 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q303 q304 (@RankCircuits.Cash.Proof.aj ℝ q5 q305 q306)
                                      have q308 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q274 q283) (RankCircuits.Cash.Proof.heqMul _ _ _ q302 q307)
                                        (@RankCircuits.Cash.Proof.both ℝ _ _ q281 q305 q306 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q278 q279 q305 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q279 q305) (@RankCircuits.Cash.Proof.aj ℝ _ q278 _))
                                        (@RankCircuits.Cash.Proof.aj ℝ _ q281 q306) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                      have q309 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q254 q308 (@RankCircuits.Cash.Proof.both ℝ _ _ q13 _ _ _ _ _
                                        (@RankCircuits.Cash.Proof.both ℝ _ _ q249 q278 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q278) (@RankCircuits.Cash.Proof.aj ℝ _ q249 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                        (@RankCircuits.Cash.Proof.aj ℝ _ q13 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                      let q310 := RankCircuits.Cash.Proof.node q281 q188
                                      have q311 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q188 q281) (@RankCircuits.Cash.Proof.aj ℝ q5 q310 q306)
                                      let q312 := RankCircuits.Cash.Proof.node q310 q306
                                      have q313 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q311 (@RankCircuits.Cash.Proof.aj ℝ q5 q13 q312)
                                      let q314 := RankCircuits.Cash.Proof.node q13 q312
                                      have q315 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q313 (@RankCircuits.Cash.Proof.aj ℝ q5 q170 q314)
                                      let q316 := RankCircuits.Cash.Proof.node q9 q187
                                      let q317 := RankCircuits.Cash.Proof.node q279 q305
                                      let q318 := RankCircuits.Cash.Proof.node q249 q317
                                      let q319 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 8507196652027394041083, 892849999999⟩ RankCircuits.Cash.Proof.eps) q278
                                      let q320 := RankCircuits.Cash.Proof.node q316 q318
                                      have q321 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q316 q318) (@RankCircuits.Cash.Proof.aj ℝ q5 q319 q320)
                                      let q322 := RankCircuits.Cash.Proof.node q170 q314
                                      have q323 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q319 q320) q322
                                      have q324 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q321 q315 q323
                                      have q325 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q190 q309 q324
                                      have q326 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 245465807579674, 17856⟩) (⟨245465808651094, 0, 17856⟩) (⟨60, 0, 0⟩) rfl
                                      have q327 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q194 q326 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                      have q328 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨60, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q317
                                      have q329 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q327 q328
                                      let q330 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨60, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q317
                                      have q331 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q329 (@RankCircuits.Cash.Proof.aj ℝ q5 q316 q330)
                                      have q332 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨8507196652027394041083, 0, 892849999999⟩) (⟨0, 8507196652027394041083, 892849999999⟩) rfl
                                      have q333 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q111 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                      have q334 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q335 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q333 q334
                                      have q336 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q332 q335 q334
                                      let q337 := RankCircuits.Cash.Proof.node q316 q330
                                      have q338 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q337
                                      have q339 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q336 q331 q338
                                      have q340 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q337) q322
                                      have q341 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q339 q340
                                      have q342 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q165 q325 q341
                                      have q343 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q207
                                      let q344 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q207) 1 RankCircuits.Cash.Proof.eps
                                      have q345 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q344 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q346 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q344 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q347 := @RankCircuits.Cash.Proof.left1 ℝ _ q298 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q344) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q344) RankCircuits.Cash.Proof.z q298 q346
                                        (@RankCircuits.Cash.Proof.azr ℝ q5 q298)
                                      have q348 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q343 q284 q49 q345 q347
                                      have q349 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q348)
                                      have q350 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q286) rfl
                                      have q351 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q344) (@Eq.refl Bool true)
                                      let q352 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q286
                                      have q353 := @RankCircuits.Cash.Proof.aj ℝ q5 q352 (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q344)
                                      have q354 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q350 q351 q353
                                      have q355 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q26
                                      have q356 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q23
                                      let q357 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q26) 1 RankCircuits.Cash.Proof.eps
                                      have q358 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q357 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q359 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q357 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      let q360 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q23) 1 RankCircuits.Cash.Proof.eps
                                      let q361 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q360
                                      have q362 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q359 (@RankCircuits.Cash.Proof.azr ℝ q5 q361)
                                      have q363 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q355 q356 q24 q358 q362
                                      have q364 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q363)
                                      have q365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q360) (@Eq.refl Bool true)
                                      have q366 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q357) (@Eq.refl Bool true)
                                      have q367 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q360) (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q357)
                                      have q368 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q365 q366 q367
                                      have q369 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q360 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q370 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q360 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q371 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q167)
                                      have q372 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q370 q371
                                      have q373 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q356 q166 q21 q369 q372
                                      have q374 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q167 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q375 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q360) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q167) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q360)
                                        (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q167) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q370 q374 q71
                                      have q376 := RankCircuits.Cash.L.negD _ _ 4 q375 (RankCircuits.Cash.L.packD _ _ q373)
                                      have q377 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q360) rfl
                                      have q378 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q167) (@Eq.refl Bool true)
                                      let q379 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q167
                                      have q380 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q377 q378 (@RankCircuits.Cash.Proof.aj ℝ q5 q361 q379)
                                      have q381 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q106 q380 q376
                                      have q382 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q361 q379) RankCircuits.Cash.Proof.Kind.eq q381
                                      have q383 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q360) rfl
                                      have q384 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q167) rfl
                                      have q385 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q360) q171
                                      have q386 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q383 q384 q385
                                      have q387 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q364 q368) (RankCircuits.Cash.Proof.heqMul _ _ _ q382 q386) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ q171 _
                                        (@RankCircuits.Cash.Proof.right0 ℝ _ _ q171 _ _ q171 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q360 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q171))
                                        (@RankCircuits.Cash.Proof.aj ℝ _ q171 _))
                                      have q388 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q349 q354) q387 (@RankCircuits.Cash.Proof.left1 ℝ _ q352 _ _ _ _
                                        (@RankCircuits.Cash.Proof.right0 ℝ _ q171 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q171) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q352 _))
                                      let q390 := RankCircuits.Cash.Proof.node q181 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q357) q265)
                                      have q391 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q180 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      let q392 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q357
                                      have q393 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q266 (@RankCircuits.Cash.Proof.azr ℝ q5 q392)
                                      have q394 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q391 q393 (@RankCircuits.Cash.Proof.azl ℝ q5 q392)
                                      have q395 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q176 q263 q355 q27 (@RankCircuits.Cash.Proof.aj ℝ q5 q181 q265) q394
                                      have q396 := @RankCircuits.Cash.L.weaken ℝ _ q26 1 3 rfl (RankCircuits.Cash.L.refute _ _ q40)
                                      have q397 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q180 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q398 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q357 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q399 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q259 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q400 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q357) q265 q392 q260 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q398 q399 q71
                                      have q401 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q397 q400 q71
                                      have q403 := fun (q389 : RankCircuits.Cash.L.D q390 3) => RankCircuits.Cash.L.orClash _ _ _ _ q395 q396 (RankCircuits.Cash.L.negD _ _ _ q401 q389)
                                      have q404 := @RankCircuits.Cash.L.unpackD ℝ q5 q390 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q403)
                                      have q405 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q180) rfl
                                      have q406 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q357) rfl
                                      have q407 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q259) rfl
                                      let q408 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q357
                                      let q409 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q259
                                      have q410 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q406 q407 (@RankCircuits.Cash.Proof.aj ℝ q5 q408 q409)
                                      let q411 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q180
                                      have q412 := @RankCircuits.Cash.Proof.aj ℝ q5 q411 (RankCircuits.Cash.Proof.node q408 q409)
                                      have q413 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q405 q410 q412
                                      have q415 := @RankCircuits.Cash.L.linkOne ℝ q5 RankCircuits.Cash.L.Rules.realLaw
                                      have q416 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl
                                      have q417 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q17 rfl
                                      have q418 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                      have q419 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl
                                      have q420 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q17 rfl
                                      have q421 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                      have q422 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q17 rfl
                                      have q423 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q424 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q91 q91 q80 q80 q422 q423
                                      have q425 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q424 q91 q419 q80 q420 q421
                                      have q426 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q425 q425 q416 q416 q417 q418
                                      have q427 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨64, 0, 0⟩) rfl
                                      have q428 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q17 rfl
                                      have q429 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q426 q134 q427 q135 q428 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                      have q430 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999⟩) rfl
                                      have q431 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1000000, 0, 0⟩) rfl
                                      have q432 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                                      have q433 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                      have q434 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q435 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q434 q433 q71
                                      have q436 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q415 q429 q430 q431 q432 q435
                                      have q437 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                      have q438 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q258 (RankCircuits.Cash.Proof.leaf
                                        ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q258 q437 (@RankCircuits.Cash.Proof.azl ℝ q5 q258)
                                      have q439 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q17 rfl
                                      have q440 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                      have q441 := RankCircuits.Cash.L.posScaleD _ _ _ _ q430 q439 q440
                                      have q442 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                      have q443 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q17 rfl
                                      have q444 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 1000000) q443
                                      have q445 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q444 q439
                                      have q446 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 1000000) q445
                                      have q447 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q257 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q448 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q447
                                      have q449 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q257)
                                      have q450 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q446 q448 q449
                                      have q451 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q450 (And.right (ssmall e))
                                      have q452 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q257) rfl
                                      have q453 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q432 q452 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q454 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q431 q453 (RankCircuits.Cash.L.packD _ _ q451)
                                      have q455 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q257 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                      have q456 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q238 q455 q71
                                      have q457 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q17 rfl
                                      have q458 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q257) rfl
                                      have q459 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q258
                                      have q460 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q457 q458 q459
                                      have q461 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q430 q460 (RankCircuits.Cash.L.negD _ _ _ q456 q454)
                                      have q462 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                      have q463 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q464 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q463 q462 q71
                                      have q465 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q464 (@RankCircuits.Cash.Proof.azl ℝ q5 q265)
                                      have q467 := fun (q414 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q265) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q263 q436 q438 q465 1 _ _ _
                                        (RankCircuits.Cash.L.packD _ _ q34) q441 q461 q414 (@Eq.refl Bool true)
                                      have q468 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q464 q399 q71
                                      have q469 := RankCircuits.Cash.L.negD _ _ _ q468 (RankCircuits.Cash.L.refute _ _ q467)
                                      have q470 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q260) RankCircuits.Cash.Proof.Kind.ge q469
                                      have q471 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q259) rfl
                                      have q472 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨10, 0, 0⟩) (⟨0, 60, 0⟩) q96 rfl
                                      have q473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) q145 rfl
                                      have q474 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q475 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q473 q472 q474
                                      have q476 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q259)
                                      have q477 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q475 q471 q476
                                      have q478 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q470 q151 q477
                                      let q480 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q344
                                      let q481 := RankCircuits.Cash.Proof.node q480 (RankCircuits.Cash.Proof.node q260 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q177))
                                      have q482 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q177) q265
                                      have q483 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q177 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q484 := @RankCircuits.Cash.Proof.both ℝ _ q260 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q177) q265 (RankCircuits.Cash.Proof.leaf
                                        ⟨1, 0, 0⟩ q177) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q266 q483 q71
                                      have q485 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q484 (@RankCircuits.Cash.Proof.azr ℝ q5 q480)
                                      have q486 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q175 q263 q343 q47 q482 q485
                                      have q487 := @RankCircuits.Cash.L.weaken ℝ _ q207 1 3 rfl (RankCircuits.Cash.L.refute _ _ q209)
                                      have q489 := fun (q479 : RankCircuits.Cash.L.D q481 3) => RankCircuits.Cash.L.orClash _ _ _ _ q486 q487 q479
                                      have q490 := @RankCircuits.Cash.L.unpackD ℝ q5 q481 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q489)
                                      have q491 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q344) rfl
                                      have q492 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q259) rfl
                                      have q493 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q177) rfl
                                      let q494 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q259
                                      let q495 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q177
                                      have q496 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q492 q493 (@RankCircuits.Cash.Proof.aj ℝ q5 q494 q495)
                                      let q497 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q344
                                      have q498 := @RankCircuits.Cash.Proof.aj ℝ q5 q497 (RankCircuits.Cash.Proof.node q494 q495)
                                      have q499 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q491 q496 q498
                                      have q500 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q259 (⟨0, 10, 0⟩) (⟨16, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                      let q501 := RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ q259
                                      have q502 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q500 (@RankCircuits.Cash.Proof.aj ℝ q5 q501 q495)
                                      let q503 := RankCircuits.Cash.Proof.node q501 q495
                                      have q504 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q502 (@RankCircuits.Cash.Proof.aj ℝ q5 q497 q503)
                                      have q505 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.node q497 q503)
                                      have q506 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q504 q505
                                      have q507 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q478 (RankCircuits.Cash.Proof.heqMul _ _ _ q490 q499) q506
                                      have q508 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q289 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q509 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q289 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q510 := @RankCircuits.Cash.Proof.left1 ℝ _ q264 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q289) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q289) RankCircuits.Cash.Proof.z q264 q509
                                        (@RankCircuits.Cash.Proof.azr ℝ q5 q264)
                                      have q511 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q285 q262 q53 q508 q510
                                      have q512 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q511)
                                      have q513 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q256) rfl
                                      have q514 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q289) rfl
                                      let q515 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q256
                                      let q516 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q289
                                      have q517 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q513 q514 (@RankCircuits.Cash.Proof.aj ℝ q5 q515 q516)
                                      have q518 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q507 (RankCircuits.Cash.Proof.heqMul _ _ _ q512 q517) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q515 q516 _ _ _
                                        (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q515 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q515) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.left1 ℝ _ q497 q503 q516 _ _
                                        (@RankCircuits.Cash.Proof.aj ℝ _ q503 q516) (@RankCircuits.Cash.Proof.aj ℝ _ q497 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                      have q519 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q259 (⟨0, 8, 0⟩) (⟨6, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                      let q520 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q259
                                      have q521 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q519 (@RankCircuits.Cash.Proof.aj ℝ q5 q520 q495)
                                      let q522 := RankCircuits.Cash.Proof.node q520 q495
                                      have q523 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q521 (@RankCircuits.Cash.Proof.aj ℝ q5 q522 q516)
                                      let q524 := RankCircuits.Cash.Proof.node q522 q516
                                      have q525 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q523 (@RankCircuits.Cash.Proof.aj ℝ q5 q408 q524)
                                      let q526 := RankCircuits.Cash.Proof.node q408 q524
                                      have q527 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q525 (@RankCircuits.Cash.Proof.aj ℝ q5 q497 q526)
                                      let q528 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q515
                                      let q529 := RankCircuits.Cash.Proof.node q411 q528
                                      have q530 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q529
                                      have q531 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q411 q528) q530
                                      have q532 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q529) (RankCircuits.Cash.Proof.node q497 q526)
                                      have q533 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q531 q527 q532
                                      have q534 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q404 q413) q518 q533
                                      let q535 := RankCircuits.Cash.Proof.node q515 q352
                                      have q536 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q535
                                      have q537 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q352 q515) q536
                                      let q538 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q535
                                      have q539 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q537 (@RankCircuits.Cash.Proof.aj ℝ q5 q411 q538)
                                      let q540 := RankCircuits.Cash.Proof.node q411 q538
                                      have q541 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q540
                                      have q542 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q539 q541
                                      have q543 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q344 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                      have q544 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q344) q171 q497 RankCircuits.Cash.Proof.z q171 q543 (@RankCircuits.Cash.Proof.azl ℝ q5 q171)
                                      have q545 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q357 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                      have q546 := @RankCircuits.Cash.Proof.right0 ℝ _ q408 q524 (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q357) RankCircuits.Cash.Proof.z q524 q545 (@RankCircuits.Cash.Proof.azl ℝ q5 q524)
                                      have q547 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q544 q546 (@RankCircuits.Cash.Proof.aj ℝ q5 q171 q524)
                                      have q548 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q540) (RankCircuits.Cash.Proof.node q171 q524)
                                      have q549 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q542 q547 q548
                                      have q550 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q388 q534 q549
                                      have q551 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q180 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                      have q552 := @RankCircuits.Cash.Proof.left1 ℝ _ q9 q187 q411 RankCircuits.Cash.Proof.z q9 q551 (@RankCircuits.Cash.Proof.azr ℝ q5 q9)
                                      have q553 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨60, 0, 0⟩) (⟨0, 60, 0⟩) rfl
                                      have q554 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q256 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                      have q555 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q286 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                      have q556 := @RankCircuits.Cash.Proof.both ℝ _ q279 q305 q515 q352 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q554 q555 q71
                                      have q557 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨60, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q317 (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q535 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q553 q556 q71
                                      have q558 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q552 q557 (@RankCircuits.Cash.Proof.azr ℝ q5 q9)
                                      have q559 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                      have q560 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q559 q558 (@RankCircuits.Cash.Proof.azl ℝ q5 q9)
                                      have q561 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q259 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                      have q562 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q177 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                      have q563 := @RankCircuits.Cash.Proof.both ℝ _ q281 q188 q520 q495 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q561 q562 q71
                                      have q564 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q289 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                      have q565 := @RankCircuits.Cash.Proof.both ℝ _ q310 q306 q522 q516 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q563 q564 q71
                                      have q566 := @RankCircuits.Cash.Proof.left1 ℝ _ q13 q312 q524 RankCircuits.Cash.Proof.z q13 q565 (@RankCircuits.Cash.Proof.azr ℝ q5 q13)
                                      have q567 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q169 q566 (@RankCircuits.Cash.Proof.azl ℝ q5 q13)
                                      have q568 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q560 q567 (@RankCircuits.Cash.Proof.aj ℝ q5 q9 q13)
                                      have q569 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q342 q550 q568
                                      have q571 := fun (q1 : ¬2 * q3 ^ 50 ≤ q3 ^ 40) => have q68 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q67 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                        have q73 := (RankCircuits.Cash.L.negD _ _ 1 q72 (RankCircuits.Cash.L.packD _ _ q68) :); have q87 := (fun (q4 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q9 q13) 5) =>
                                        RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q14 q15 q76 q79 _ _ 1 6 q82 (RankCircuits.Cash.L.refute _ _ q46) (RankCircuits.Cash.L.negD _ _ 2 q75 q73) (RankCircuits.Cash.L.negD _ _ _ q85 q4)
                                        (@Eq.refl Bool true) :); have q88 := (RankCircuits.Cash.L.negD _ _ _ q85 (RankCircuits.Cash.L.refute _ _ q87) :); have q89 := (@RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node
                                        (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q78) RankCircuits.Cash.Proof.Kind.gt q88 :); have q570 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q89 q569
                                        (@RankCircuits.Cash.Proof.both ℝ _ _ q78 q9 q13 _ _ _ q77 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q12 _ _ (@Eq.refl Bool true)) q71) :); (RankCircuits.Cash.Proof.hfalse q570 :)
                                      exact Classical.byContradiction q571)
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      have q3 := @one_le_radius_dir (I e) (instFintypeSum (Fin e.d) Tag) c
                      have q6 := @RankCircuits.Cash.Rules.abs_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (radius p - radius (dir c))
                      have q9 := fun (q1 : ¬(1 - e.s ^ 40) * over c ≤ radius p) => have q2 : ((radius p) : ℝ) < ((1 - e.s ^ 40) * ((1 + e.s ^ 50) * radius (dir c))) := ((not_le.mp q1) :); have q4 : (1 : ℝ) ≤ (radius (dir c)) := (q3 :);
                        have q5 : (1 : ℝ) ≤ (radius (dir c)) := (q3 :); have q7 : ((-(radius p - radius (dir c))) : ℝ) ≤ (|radius p - radius (dir c)|) := ((And.left (And.right (And.right q6))) :);
                        (lt_irrefl _ (by linear_combination diff + q2 + (mul_nonneg (sub_nonneg.mpr t) (le_of_lt (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (sub_nonneg.mpr q4)))) + (mul_nonneg (mul_self_nonneg (e.s ^ 20))
                                           (mul_nonneg (mul_self_nonneg (e.s ^ 25)) (le_of_lt (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (sub_nonneg.mpr q5))))) + q7 : (0 : ℝ) < 0) :)
                      exact Classical.byContradiction q9)
                   | (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @RankCircuits.Cash.Rules.abs_rule ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) (radius p - radius (dir c))
                      have q6 := fun (q1 : ¬radius p ≤ over c) => have q3 : ((radius p - radius (dir c)) : ℝ) ≤ (|radius p - radius (dir c)|) := ((And.left (And.right q2)) :);
                        have q4 : (((1 + e.s ^ 50) * radius (dir c)) : ℝ) < (radius p) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 + q4 + diff : (0 : ℝ) < 0) :)
                      exact Classical.byContradiction q6))

set_option maxHeartbeats 4000000 in
/-- Tight mass estimates if slopes close to center relative to radius. -/
theorem sandwich (K : Sector (I e)) (c w : Slope (I e)) (h : (K : Set (Slope (I e))) = rect c w)
    (hw : ∀ i, 0 < w i) (hn : ∀ x ∈ K, Close c (dir x)) :
    dens (I e) (over c) * (∏ i, w i) ≤ K.mass ∧
    (1-e.s^30)*K.mass ≤ dens (I e) (over c) * (∏ i, w i) := by
  rw [← volume_rect c w (fun i => (hw i).le), ← h]
  refine ⟨angular_lower K.compact.measurableSet _ (over_pos _) (fun _ hx => (near (hn _ hx)).2),
    ?_⟩
  have h40 : 0 < 1-e.s^40 := by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := e.s
                                 let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                 let q5 := RankCircuits.Cash.Proof.pre q2 40 RankCircuits.Cash.Proof.eps
                                 let q6 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5)) 1 RankCircuits.Cash.Proof.eps
                                 let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                 have q8 := @RankCircuits.Cash.L.linkOne ℝ q4 RankCircuits.Cash.L.Rules.realLaw
                                 have q9 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
                                 have q10 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                 have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q10) rfl
                                 have q12 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q11
                                 have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q10) rfl
                                 have q14 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q12 q13
                                 have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q10) rfl
                                 have q16 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q14 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q15
                                 have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 5 q10) rfl
                                 have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q17
                                 have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 10 10 q10) rfl
                                 have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
                                 have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 20 20 q10) rfl
                                 have q22 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q20 q21
                                 have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q24 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q22 q23) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q27 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                 have q28 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q25 q26 q27
                                 have q29 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q24 q28) (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                 have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q32 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q31 q23 q27
                                 have q37 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                 have q38 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                 have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q40 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                 have q41 := RankCircuits.Cash.L.log2Upper _ _ q38 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q39 q40)
                                 have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q10 rfl
                                 have q43 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q43 rfl
                                 have q45 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q42 q44 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q46 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q37 q45 (RankCircuits.Cash.L.packD _ _ q41)
                                 have q47 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                   (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q46
                                 have q48 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨427504694996232486039, 0, 11160624999⟩) rfl
                                 have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨427504694996232486039, 0, 11160624999⟩) (⟨427504694996232486039, 0, 11160624999⟩) q10 rfl
                                 have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨427504694996232486039, 0, 11160624999⟩) (⟨0, 986814232044960, 17856⟩) q43 rfl
                                 have q51 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q49 q50 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q52 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q47 q48 q51
                                 have q53 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 17856⟩) rfl
                                 have q54 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                 have q55 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
                                 have q56 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨15625, 0, 0⟩) rfl
                                 have q57 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q57 rfl
                                 have q59 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q59 (@Eq.refl Bool true)
                                 have q61 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                 have q62 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q63 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q38 q54 q55 q56 q58 q60 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q61 q62) (@Eq.refl Bool true)
                                 have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q43 rfl
                                 have q65 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q65 (@Eq.refl Bool true)
                                 have q67 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q68 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q66 q64 q67
                                 have q69 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q53 q68 (RankCircuits.Cash.L.packD _ _ q63)
                                 have q70 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q69
                                 have q71 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨40, 0, 0⟩) rfl
                                 have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨40, 0, 0⟩) (⟨0, 9951040, 17856⟩) q43 rfl
                                 have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) (⟨40, 0, 0⟩) q65 rfl
                                 have q74 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 9951040, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q75 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q73 q72 q74
                                 have q76 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q70 q71 q75
                                 have q77 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 986814232044960, 17856⟩) (⟨0, 9951040, 17856⟩) (⟨0, 986814241996000, 17856⟩) rfl
                                 have q78 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 11160624999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩
                                   (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q79 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 11160624999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                   ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf
                                   ⟨0, 986814241996000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q80 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q78 q77 q79
                                 have q81 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q52 q76 q80
                                 have q82 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 20 RankCircuits.Cash.Proof.eps))
                                 have q83 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                 let q84 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 20 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                                 have q85 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q84 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q86 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q84 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q87 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q84
                                 let q88 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q84
                                 have q89 := @RankCircuits.Cash.Proof.left1 ℝ _ q7 q87 q88 RankCircuits.Cash.Proof.z q7 q86 (@RankCircuits.Cash.Proof.azr ℝ q4 q7)
                                 have q90 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q82 q83 q21 q85 q89
                                 have q91 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q90)
                                 have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q6) (@Eq.refl Bool true)
                                 have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q84) (@Eq.refl Bool true)
                                 let q94 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                 have q95 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q92 q93 (@RankCircuits.Cash.Proof.aj ℝ q4 q94 q88)
                                 let q96 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps)
                                 have q97 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q96
                                 let q98 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 4 RankCircuits.Cash.Proof.eps)
                                 have q99 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q98
                                 let q100 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q96) 1 RankCircuits.Cash.Proof.eps
                                 have q101 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q100 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q102 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q100 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q103 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q98) 1 RankCircuits.Cash.Proof.eps
                                 let q104 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q103
                                 have q105 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q102 (@RankCircuits.Cash.Proof.azr ℝ q4 q104)
                                 have q106 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q97 q99 q13 q101 q105
                                 have q107 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q106)
                                 have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q103) (@Eq.refl Bool true)
                                 have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q100) (@Eq.refl Bool true)
                                 let q110 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q103
                                 let q111 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q100
                                 have q112 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q108 q109 (@RankCircuits.Cash.Proof.aj ℝ q4 q110 q111)
                                 have q113 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q91 q95) (RankCircuits.Cash.Proof.heqMul _ _ _ q107 q112) (@RankCircuits.Cash.Proof.both ℝ _ q94 q88 q110 q111 _ _ _
                                   (@RankCircuits.Cash.Proof.aj ℝ _ q94 q110) (@RankCircuits.Cash.Proof.aj ℝ _ q88 q111) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                 have q114 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                 have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                 have q116 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q117 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q115 q116
                                 have q118 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q38 q117)
                                 have q119 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q120 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q115 q119 q27
                                 have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q10 rfl
                                 have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q43 rfl
                                 have q123 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q121 q122 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q124 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q114 q123 (RankCircuits.Cash.L.negD _ _ 1 q120 q118)
                                 have q125 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                 have q126 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q25 q125 q27
                                 have q127 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                   (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                   (RankCircuits.Cash.L.negD _ _ _ q126 q124)
                                 have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨427504694996232486039, 0, 11160624999⟩) (⟨0, 427504694996232486039, 11160624999⟩) q10 rfl
                                 have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨427504694996232486039, 0, 11160624999⟩) (⟨986814246281680, 0, 17856⟩) q43 rfl
                                 have q130 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q128 q129 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q131 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q127 q48 q130
                                 have q132 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q113 q131 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                   (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                 have q133 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨427504694996232486039, 0, 11160624999⟩) (⟨0, 427504694996232486039, 11160624999⟩) rfl
                                 have q134 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q135 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q133 q134
                                 have q136 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 986814241996000, 17856⟩) (⟨986814246281680, 0, 17856⟩) (⟨240, 0, 0⟩) rfl
                                 let q137 := RankCircuits.Cash.Proof.node q94 q110
                                 have q138 := @RankCircuits.Cash.Proof.aj ℝ q4 q137 (RankCircuits.Cash.Proof.leaf ⟨240, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q139 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q136 q138
                                 let q140 := RankCircuits.Cash.Proof.node q137 (RankCircuits.Cash.Proof.leaf ⟨240, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q141 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q140
                                 have q142 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q135 q139 q141
                                 let q143 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q140
                                 let q144 := RankCircuits.Cash.Proof.node q88 q111
                                 have q145 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q142 (@RankCircuits.Cash.Proof.aj ℝ q4 q143 q144)
                                 have q146 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q81 q132 q145
                                 let q147 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 5 RankCircuits.Cash.Proof.eps)
                                 have q148 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q147
                                 have q149 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 10 RankCircuits.Cash.Proof.eps))
                                 let q150 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q147) 1 RankCircuits.Cash.Proof.eps
                                 have q151 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q150 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q152 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q150 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q153 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 10 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                                 let q154 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q153
                                 have q155 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q152 (@RankCircuits.Cash.Proof.azr ℝ q4 q154)
                                 have q156 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q148 q149 q17 q151 q155
                                 have q157 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q156)
                                 have q158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q153) (@Eq.refl Bool true)
                                 have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q150) (@Eq.refl Bool true)
                                 let q160 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q150
                                 have q161 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q153) q160
                                 have q162 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q158 q159 q161
                                 have q163 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
                                 have q164 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q153 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q165 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q153 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q166 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q84
                                 have q167 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q165 (@RankCircuits.Cash.Proof.azl ℝ q4 q166)
                                 have q168 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q149 q82 q19 q164 q167
                                 have q169 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q170 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q153) q166 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q153) (RankCircuits.Cash.Proof.leaf
                                   ⟨0, 1, 0⟩ q84) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q165 q169 q27
                                 have q171 := RankCircuits.Cash.L.negD _ _ 4 q170 (RankCircuits.Cash.L.packD _ _ q168)
                                 have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q153) rfl
                                 have q173 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q84) rfl
                                 let q174 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q84
                                 have q175 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q172 q173 (@RankCircuits.Cash.Proof.aj ℝ q4 q154 q174)
                                 have q176 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q163 q175 q171
                                 have q177 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q154 q174) RankCircuits.Cash.Proof.Kind.eq q176
                                 have q178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q153) rfl
                                 have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q84) rfl
                                 have q180 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q153) q87
                                 have q181 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q178 q179 q180
                                 have q182 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q157 q162) (RankCircuits.Cash.Proof.heqMul _ _ _ q177 q181) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q160 _ q87 _
                                   (@RankCircuits.Cash.Proof.right0 ℝ _ _ q87 _ _ q87 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q153 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q87)) (@RankCircuits.Cash.Proof.aj ℝ _ q87 q160))
                                 let q184 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q150
                                 let q185 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                 let q186 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q185
                                 let q187 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q186) 1 RankCircuits.Cash.Proof.eps
                                 let q188 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q187
                                 let q189 := RankCircuits.Cash.Proof.node q104 (RankCircuits.Cash.Proof.node q184 q188)
                                 have q190 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q186
                                 have q191 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q103 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q192 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q187 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let q193 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q150
                                 have q194 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q192 (@RankCircuits.Cash.Proof.azr ℝ q4 q193)
                                 have q195 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q191 q194 (@RankCircuits.Cash.Proof.azl ℝ q4 q193)
                                 have q196 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q99 q190 q148 q15 (@RankCircuits.Cash.Proof.aj ℝ q4 q104 q188) q195
                                 have q200 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q27
                                 have q201 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q200 (@RankCircuits.Cash.Proof.azr ℝ q4 q186)
                                 have q202 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q201 (And.left (ssmall e))
                                 have q204 := fun (q199 : RankCircuits.Cash.L.D q96 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q11 1 1 _ (RankCircuits.Cash.L.packD _ _ q202) (RankCircuits.Cash.L.packD _ _ q202) q199 rfl
                                 have q206 := fun (q198 : RankCircuits.Cash.L.D q98 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q13 _ _ _ (RankCircuits.Cash.L.refute _ _ q204) (RankCircuits.Cash.L.refute _ _ q204) q198 rfl
                                 have q208 := fun (q197 : RankCircuits.Cash.L.D q147 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q15 _ 1 _ (RankCircuits.Cash.L.refute _ _ q206) (RankCircuits.Cash.L.packD _ _ q202) q197 rfl
                                 have q209 := @RankCircuits.Cash.L.weaken ℝ _ q147 1 3 rfl (RankCircuits.Cash.L.refute _ _ q208)
                                 have q210 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q211 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q150 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q212 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q187 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 let q213 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q187
                                 have q214 := @RankCircuits.Cash.Proof.both ℝ _ q184 q188 q193 q213 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q211 q212 q27
                                 have q215 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q210 q214 q27
                                 have q217 := fun (q183 : RankCircuits.Cash.L.D q189 3) => RankCircuits.Cash.L.orClash _ _ _ _ q196 q209 (RankCircuits.Cash.L.negD _ _ _ q215 q183)
                                 have q218 := @RankCircuits.Cash.L.unpackD ℝ q4 q189 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q217)
                                 have q219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q103) rfl
                                 have q220 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q150) rfl
                                 have q221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q187) rfl
                                 let q222 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q150
                                 let q223 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q187
                                 have q224 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q220 q221 (@RankCircuits.Cash.Proof.aj ℝ q4 q222 q223)
                                 let q225 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q103
                                 have q226 := @RankCircuits.Cash.Proof.aj ℝ q4 q225 (RankCircuits.Cash.Proof.node q222 q223)
                                 have q227 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q219 q224 q226
                                 have q229 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨8, 0, 0⟩) rfl
                                 have q230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q10 rfl
                                 have q231 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                 have q232 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl
                                 have q233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q10 rfl
                                 have q234 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                 have q235 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q10 rfl
                                 have q236 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q237 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q38 q38 q55 q55 q235 q236
                                 have q238 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q237 q38 q232 q55 q233 q234
                                 have q239 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q238 q238 q229 q229 q230 q231
                                 have q240 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨64, 0, 0⟩) rfl
                                 have q241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q10 rfl
                                 have q242 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q239 q54 q240 q56 q241 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                 have q243 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999⟩) rfl
                                 have q244 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000000, 0, 0⟩) rfl
                                 have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                 have q246 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                 have q247 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q248 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q247 q246 q27
                                 have q249 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q8 q242 q243 q244 q245 q248
                                 have q250 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                 have q251 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q186 (RankCircuits.Cash.Proof.leaf
                                   ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q186 q250 (@RankCircuits.Cash.Proof.azl ℝ q4 q186)
                                 have q252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q10 rfl
                                 have q253 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                 have q254 := RankCircuits.Cash.L.posScaleD _ _ _ _ q243 q252 q253
                                 have q255 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                 have q256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q10 rfl
                                 have q257 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 1000000) q256
                                 have q258 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q257 q252
                                 have q259 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 1 1000000) q258
                                 have q260 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q185 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q261 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q260
                                 have q262 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q185)
                                 have q263 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q259 q261 q262
                                 have q264 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q263 (And.right (ssmall e))
                                 have q265 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q185) rfl
                                 have q266 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q245 q265 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q267 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q244 q266 (RankCircuits.Cash.L.packD _ _ q264)
                                 have q268 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q185 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                 have q269 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q25 q268 q27
                                 have q270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q10 rfl
                                 have q271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q185) rfl
                                 have q272 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q186
                                 have q273 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q270 q271 q272
                                 have q274 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q243 q273 (RankCircuits.Cash.L.negD _ _ _ q269 q267)
                                 have q275 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                 have q276 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q277 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q276 q275 q27
                                 have q278 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q277 (@RankCircuits.Cash.Proof.azl ℝ q4 q188)
                                 have q280 := fun (q228 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q188) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q190 q249 q251 q278 1 _ _ _
                                   (RankCircuits.Cash.L.packD _ _ q202) q254 q274 q228 (@Eq.refl Bool true)
                                 have q281 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q277 q212 q27
                                 have q282 := RankCircuits.Cash.L.negD _ _ _ q281 (RankCircuits.Cash.L.refute _ _ q280)
                                 have q283 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q213) RankCircuits.Cash.Proof.Kind.ge q282
                                 have q284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q187) rfl
                                 have q285 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨40, 0, 0⟩) (⟨0, 240, 0⟩) q43 rfl
                                 have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) q65 rfl
                                 have q287 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q288 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q286 q285 q287
                                 have q289 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ q187)
                                 have q290 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q288 q284 q289
                                 have q291 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q283 q71 q290
                                 have q292 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q187 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q293 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q187 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q294 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q100
                                 have q295 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q293 (@RankCircuits.Cash.Proof.azl ℝ q4 q294)
                                 have q296 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q190 q97 q11 q292 q295
                                 have q297 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q100 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q298 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q187) q294 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q187) (RankCircuits.Cash.Proof.leaf
                                   ⟨0, 1, 0⟩ q100) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q293 q297 q27
                                 have q299 := RankCircuits.Cash.L.negD _ _ 4 q298 (RankCircuits.Cash.L.packD _ _ q296)
                                 have q300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q187) rfl
                                 have q301 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q100) rfl
                                 let q302 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q100
                                 have q303 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q300 q301 (@RankCircuits.Cash.Proof.aj ℝ q4 q188 q302)
                                 have q304 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q163 q303 q299
                                 have q305 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q188 q302) RankCircuits.Cash.Proof.Kind.eq q304
                                 have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q187) rfl
                                 have q307 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨32, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q100) rfl
                                 let q308 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q100
                                 have q309 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q187) q308
                                 have q310 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q306 q307 q309
                                 have q311 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q187 (⟨0, 40, 0⟩) (⟨32, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                 let q312 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q187
                                 have q313 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q311 (@RankCircuits.Cash.Proof.aj ℝ q4 q312 q308)
                                 let q314 := RankCircuits.Cash.Proof.node q312 q308
                                 have q315 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q314
                                 have q316 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q313 q315
                                 have q317 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q291 (RankCircuits.Cash.Proof.heqMul _ _ _ q305 q310) q316
                                 have q318 := @RankCircuits.Cash.Proof.aj ℝ q4 q225 (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 let q319 := RankCircuits.Cash.Proof.node q225 (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q320 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q319
                                 have q321 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q318 q320
                                 have q322 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q187 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                 have q323 := @RankCircuits.Cash.Proof.right0 ℝ _ q312 q308 q223 RankCircuits.Cash.Proof.z q308 q322 (@RankCircuits.Cash.Proof.azl ℝ q4 q308)
                                 let q324 := RankCircuits.Cash.Proof.node q222 q308
                                 have q325 := @RankCircuits.Cash.Proof.left1 ℝ _ q222 q223 q314 q308 q324 q323 (@RankCircuits.Cash.Proof.aj ℝ q4 q222 q308)
                                 let q326 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q319
                                 have q327 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q321 q325 (@RankCircuits.Cash.Proof.aj ℝ q4 q326 q324)
                                 have q328 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q218 q227) q317 q327
                                 have q329 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q150 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                 have q330 := @RankCircuits.Cash.Proof.right0 ℝ _ q222 q308 q160 RankCircuits.Cash.Proof.z q308 q329 (@RankCircuits.Cash.Proof.azl ℝ q4 q308)
                                 let q331 := RankCircuits.Cash.Proof.node q87 q308
                                 have q332 := @RankCircuits.Cash.Proof.left1 ℝ _ q87 q160 q324 q308 q331 q330 (@RankCircuits.Cash.Proof.aj ℝ q4 q87 q308)
                                 have q333 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q332 (@RankCircuits.Cash.Proof.aj ℝ q4 q326 q331)
                                 have q334 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q182 q328 q333
                                 have q335 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) rfl
                                 have q336 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q103 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                 have q337 := @RankCircuits.Cash.Proof.left1 ℝ _ q94 q110 q225 RankCircuits.Cash.Proof.z q94 q336 (@RankCircuits.Cash.Proof.azr ℝ q4 q94)
                                 have q338 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨240, 0, 0⟩) (⟨0, 240, 0⟩) rfl
                                 have q339 := @RankCircuits.Cash.Proof.both ℝ _ q137 (RankCircuits.Cash.Proof.leaf ⟨240, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q225 (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q94 RankCircuits.Cash.Proof.z q94 q337 q338 (@RankCircuits.Cash.Proof.azr ℝ q4 q94)
                                 have q340 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q335 q339 (@RankCircuits.Cash.Proof.azl ℝ q4 q94)
                                 have q341 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q84 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                 have q342 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q100 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                 have q343 := @RankCircuits.Cash.Proof.both ℝ _ q88 q111 q87 q308 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q341 q342 q27
                                 have q344 := @RankCircuits.Cash.Proof.both ℝ _ q143 q144 q326 q331 q94 RankCircuits.Cash.Proof.z q94 q340 q343 (@RankCircuits.Cash.Proof.azr ℝ q4 q94)
                                 have q345 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q146 q334 q344
                                 have q346 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q348 := fun (q1 : ¬0 < 1 - q2 ^ 40) => have q30 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q29 (@RankCircuits.Cash.Proof.negLT ℝ _ _ _ q1) :);
                                   have q33 := (RankCircuits.Cash.L.negD _ _ 5 q32 (RankCircuits.Cash.L.packD _ _ q30) :); have q35 := (fun (q3 : RankCircuits.Cash.L.D q7 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _
                                   (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) q8 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                   (@RankCircuits.Cash.Proof.azr ℝ q4 q7) _ 1 5 _ (@RankCircuits.Cash.L.topD ℝ _ _) (RankCircuits.Cash.L.packD _ _ q9) (RankCircuits.Cash.L.negD _ _ 6 q28 q33) q3 rfl :);
                                   have q36 := (@RankCircuits.Cash.L.unpackD ℝ q4 q7 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q35) :);
                                   have q347 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q36 q345 q346 :); (RankCircuits.Cash.Proof.hfalse q347 :)
                                 exact Classical.byContradiction q348)
  calc
    _ ≤ (1-e.s^40)^(dim (I e)+1) * K.mass :=
      mul_le_mul_of_nonneg_right (trim e le_rfl) K.mass_pos.le
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left
        (angular_upper K.compact.measurableSet K.compact.measure_lt_top.ne _
          (mul_pos h40 (over_pos c)) (fun _ hx => (near (hn _ hx)).1))
        (pow_nonneg h40.le _)).trans ?_
      exact le_of_eq (by unfold dens; rw [mul_pow]; field_simp; rfl)

namespace Target

variable {Z : Sector (I e)} (T : Target e Z)

def Rx (k : T.Key) := over (T.center k)
def Ry := over T.c

set_option maxHeartbeats 4000000 in
theorem rx_small (k : T.Key) : T.Rx k ≤ e.s⁻¹ ^ 25 := by
  have a : radius (dir (T.center k)) ≤ e.s⁻¹ * U e := by
    apply rad_le (U_pos e).le
    rintro (_|i)
    · rw [dir_none]; (set_option backward.isDefEq.respectTransparency false in
                      let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                      have q3 := @RankCircuits.Cash.L.packD _ q2 _ _ (@RankCircuits.Cash.L.linkSame ℝ _ _ _ _ _ _ (@RankCircuits.Cash.L.linkGiven ℝ _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _))
                        (@RankCircuits.Cash.L.linkOne ℝ _ _) (@RankCircuits.Cash.Proof.azr ℝ _ _))
                      have q4 := @RankCircuits.Cash.Proof.epsR ℝ q2 (RankCircuits.Cash.Proof.pre (Real.log 1) 1 RankCircuits.Cash.Proof.eps)
                      have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q4 rfl
                      have q6 := RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.L.unpackD _ _ q3) q5
                      have q7 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                      let q8 := e.s
                      let q9 := q8⁻¹
                      have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 1 1 q7) rfl
                      let q11 := RankCircuits.Cash.Proof.pre (Real.log q9) 1 RankCircuits.Cash.Proof.eps
                      have q12 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q11 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q13 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Real.log q9)
                      have q14 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q9) q13
                      let q15 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q9 2 RankCircuits.Cash.Proof.eps)
                      have q16 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q15
                      have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q11 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      let q18 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q15) 1 RankCircuits.Cash.Proof.eps
                      let q19 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q18
                      have q20 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q17 (@RankCircuits.Cash.Proof.azr ℝ q2 q19)
                      have q21 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q14 q16 q10 q12 q20
                      have q22 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q21)
                      have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q18) (@Eq.refl Bool true)
                      have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q11) rfl
                      let q25 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q18
                      have q26 := @RankCircuits.Cash.Proof.aj ℝ q2 q25 (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q11)
                      have q27 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q23 q24 q26
                      let q29 := RankCircuits.Cash.Proof.pre q9 20 RankCircuits.Cash.Proof.eps
                      let q30 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q29
                      let q31 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q30) 1 RankCircuits.Cash.Proof.eps
                      let q32 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q31
                      let q33 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log |1|) 1 RankCircuits.Cash.Proof.eps)) q32
                      have q34 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q30
                      have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 10 10 q7) rfl
                      let q38 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q9 10 RankCircuits.Cash.Proof.eps)
                      have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 5 5 q7) rfl
                      let q41 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q9 5 RankCircuits.Cash.Proof.eps)
                      have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 4 1 q7) rfl
                      let q44 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q9 4 RankCircuits.Cash.Proof.eps)
                      have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q9 _ _ _ 2 2 q7) rfl
                      have q48 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q2 q8)
                      let q54 := RankCircuits.Cash.Proof.pre q8 1 RankCircuits.Cash.Proof.eps
                      have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q56 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q8) q55
                      have q57 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q54)
                      have q58 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q56 q57
                      have q60 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q8 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q8) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                        (@RankCircuits.Cash.Proof.normZero ℝ q2) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (ssmall e))
                      have q61 := RankCircuits.Cash.L.negD _ _ 1 q55 (RankCircuits.Cash.L.packD _ _ q60)
                      have q63 := fun (q53 : q8 ≤ 0) => have q59 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q58 q53 :); have q62 := (RankCircuits.Cash.L.intersect _ 5 2
                        (RankCircuits.Cash.L.packD _ _ q59) q61 :); (RankCircuits.Cash.L.botD _ q62 :)
                      have q64 := fun (q47 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q9 1 RankCircuits.Cash.Proof.eps)) 6) => have q52 := (fun (q49 : 0 < q8⁻¹) =>
                        have q50 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q8 q8 _ _
                        (@RankCircuits.Cash.Proof.normAtom ℝ _ q8) (@RankCircuits.Cash.Proof.normAtom ℝ _ q8) (@RankCircuits.Cash.Proof.normAtom ℝ q2 q9)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _)
                        (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q49 :); have q51 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q50) q47 :); (RankCircuits.Cash.L.botD _ q51 :) :);
                        (Or.elim (And.left (And.right q48)) q52 q63 :)
                      have q66 := fun (q46 : RankCircuits.Cash.L.D q15 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q10 _ _ _ (RankCircuits.Cash.L.refute _ _ q64) (RankCircuits.Cash.L.refute _ _ q64) q46 rfl
                      have q68 := fun (q43 : RankCircuits.Cash.L.D q44 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q45 _ _ _ (RankCircuits.Cash.L.refute _ _ q66) (RankCircuits.Cash.L.refute _ _ q66) q43 rfl
                      have q70 := fun (q40 : RankCircuits.Cash.L.D q41 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q42 _ _ _ (RankCircuits.Cash.L.refute _ _ q68) (RankCircuits.Cash.L.refute _ _ q64) q40 rfl
                      have q72 := fun (q37 : RankCircuits.Cash.L.D q38 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q39 _ _ _ (RankCircuits.Cash.L.refute _ _ q70) (RankCircuits.Cash.L.refute _ _ q70) q37 rfl
                      have q74 := fun (q35 : RankCircuits.Cash.L.D q30 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q36 _ _ _ (RankCircuits.Cash.L.refute _ _ q72) (RankCircuits.Cash.L.refute _ _ q72) q35 rfl
                      have q75 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q9 1 _ q15 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q9 _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q9)) q10) q45
                      have q76 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q75 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q9) q42
                      have q77 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q76 q39
                      have q78 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q77 q36
                      have q79 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q80 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (|1|)) (RankCircuits.Cash.Proof.normNeg _ _ _ q78 q79) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                      have q82 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q83 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre |1| 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q84 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                      have q85 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q82 q83 q84
                      have q87 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Real.log |1|)
                      have q88 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (|1|)) q87
                      have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre |1| 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q90 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q89 (@RankCircuits.Cash.Proof.azr ℝ q2 q30)
                      have q91 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Real.log |1|) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q92 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q31
                      have q93 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q91 (@RankCircuits.Cash.Proof.azl ℝ q2 q92)
                      have q94 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre |1| 1 RankCircuits.Cash.Proof.eps))
                      have q95 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Real.log |1|) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q96 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q97 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log |1|) 1 RankCircuits.Cash.Proof.eps)) q32 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                        (RankCircuits.Cash.Proof.pre (Real.log |1|) 1 RankCircuits.Cash.Proof.eps)) q92 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q95 q96 q84
                      have q102 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q38
                      let q103 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q38) 1 RankCircuits.Cash.Proof.eps
                      have q104 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q103 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q105 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q103 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      let q106 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q103
                      let q107 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q103
                      have q108 := @RankCircuits.Cash.Proof.left1 ℝ _ q92 q106 q107 RankCircuits.Cash.Proof.z q92 q105 (@RankCircuits.Cash.Proof.azr ℝ q2 q92)
                      have q109 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q102 q34 q36 q104 q108
                      have q110 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q109)
                      let q112 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q41) 1 RankCircuits.Cash.Proof.eps
                      let q113 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q112
                      let q114 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q44) 1 RankCircuits.Cash.Proof.eps
                      let q115 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                      let q116 := RankCircuits.Cash.Proof.node q113 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q114) q115)
                      have q117 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q44
                      have q118 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q41
                      let q119 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q114
                      let q120 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                      have q121 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q114 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q123 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q121 q122 q84
                      have q124 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q123 (@RankCircuits.Cash.Proof.azr ℝ q2 q113)
                      have q125 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q117 q14 q118 q42 (@RankCircuits.Cash.Proof.aj ℝ q2 q119 q120) q124
                      have q126 := @RankCircuits.Cash.L.weaken ℝ _ q41 1 3 rfl (RankCircuits.Cash.L.refute _ _ q70)
                      have q128 := fun (q111 : RankCircuits.Cash.L.D q116 3) => RankCircuits.Cash.L.orClash _ _ _ _ q125 q126 q111
                      have q129 := @RankCircuits.Cash.L.unpackD ℝ q2 q116 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q128)
                      have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q112) (@Eq.refl Bool true)
                      have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q114) rfl
                      have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q11) rfl
                      have q133 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q131 q132 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      let q134 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q112
                      let q135 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q114
                      have q136 := @RankCircuits.Cash.Proof.aj ℝ q2 q134 (RankCircuits.Cash.Proof.node q135 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q11))
                      have q137 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q130 q133 q136
                      have q138 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q110 (RankCircuits.Cash.Proof.heqMul _ _ _ q129 q137) (@RankCircuits.Cash.Proof.both ℝ _ q92 q106 q134 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q92 q134)
                        (@RankCircuits.Cash.Proof.right1 ℝ _ q135 _ q106 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q106 _) (@RankCircuits.Cash.Proof.aj ℝ _ q135 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      have q139 := @RankCircuits.Cash.Proof.right0 ℝ _ q92 q134 q32 RankCircuits.Cash.Proof.z q134 q96 (@RankCircuits.Cash.Proof.azl ℝ q2 q134)
                      let q140 := RankCircuits.Cash.Proof.node q25 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log |1|) 1 RankCircuits.Cash.Proof.eps))
                      have q141 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q139 (@RankCircuits.Cash.Proof.aj ℝ q2 q140 q134)
                      have q142 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q11 (⟨0, 16, 0⟩) (⟨0, 4, 0⟩) (⟨0, 20, 0⟩) rfl
                      let q143 := RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ q11
                      have q144 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q142 (@RankCircuits.Cash.Proof.aj ℝ q2 q143 q106)
                      let q145 := RankCircuits.Cash.Proof.node q143 q106
                      have q146 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q144 (@RankCircuits.Cash.Proof.aj ℝ q2 q135 q145)
                      let q147 := RankCircuits.Cash.Proof.node q140 q134
                      let q148 := RankCircuits.Cash.Proof.node q135 q145
                      have q149 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q141 q146 (@RankCircuits.Cash.Proof.aj ℝ q2 q147 q148)
                      have q151 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl
                      have q152 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q18 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q153 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q18 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q154 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q18) q119 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q18) RankCircuits.Cash.Proof.z q119 q153
                        (@RankCircuits.Cash.Proof.azl ℝ q2 q119)
                      have q155 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q16 q117 q45 q152 q154
                      have q156 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q157 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q153 q156 q84
                      have q158 := RankCircuits.Cash.L.negD _ _ 4 q157 (RankCircuits.Cash.L.packD _ _ q155)
                      have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q18) rfl
                      have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q114) rfl
                      let q161 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q114
                      have q162 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q159 q160 (@RankCircuits.Cash.Proof.aj ℝ q2 q19 q161)
                      have q163 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q151 q162 q158
                      have q164 := @RankCircuits.Cash.L.unpackD ℝ q2 (RankCircuits.Cash.Proof.node q19 q161) RankCircuits.Cash.Proof.Kind.eq q163
                      have q165 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q18) rfl
                      have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q114) rfl
                      let q167 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q18
                      let q168 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q114
                      have q169 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q165 q166 (@RankCircuits.Cash.Proof.aj ℝ q2 q167 q168)
                      have q170 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨50000000, 0, 34657358⟩) rfl
                      have q171 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                      have q172 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                      have q173 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                      have q174 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q172 q173
                      have q175 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q171 q174)
                      have q176 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                        (⟨0, 1, 0⟩) rfl
                      have q177 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q172 q176 q84
                      have q178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q7 rfl
                      have q179 := @RankCircuits.Cash.Proof.epsR ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                      have q180 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q179 rfl
                      have q181 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q178 q180 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q182 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q170 q181 (RankCircuits.Cash.L.negD _ _ 1 q177 q175)
                      have q183 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q184 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                        (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                      have q185 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q183 q184 q84
                      have q186 := @RankCircuits.Cash.L.unpackD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                        (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                        (RankCircuits.Cash.L.negD _ _ _ q185 q182)
                      have q187 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨427504694996232486039, 0, 22321249999⟩) rfl
                      have q188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨427504694996232486039, 0, 22321249999⟩) (⟨0, 427504694996232486039, 22321249999⟩) q7 rfl
                      have q189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨427504694996232486039, 0, 22321249999⟩) (⟨493407123140840, 0, 17856⟩) q179 rfl
                      have q190 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q188 q189 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q191 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q186 q187 q190
                      have q192 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 248775⟩) rfl
                      have q193 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                      have q194 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl
                      have q195 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨15625, 0, 0⟩) rfl
                      have q196 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                      have q197 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q196 rfl
                      have q198 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                      have q199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q198 (@Eq.refl Bool true)
                      have q200 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                        (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                      have q201 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                      have q202 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q200 q201
                      have q203 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q171 q193 q194 q195 q197 q199 q202 (@Eq.refl Bool true)
                      have q204 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                        (⟨17857, 0, 0⟩) (⟨0, 17857, 0⟩) rfl
                      have q205 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q200 q204 q84
                      have q206 := RankCircuits.Cash.L.negD _ _ 1 q205 (RankCircuits.Cash.L.packD _ _ q203)
                      have q207 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 248775⟩) (⟨1, 0, 0⟩) q179 rfl
                      have q208 := @RankCircuits.Cash.Proof.epsR ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                      have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 17857, 0⟩) (⟨1, 0, 248775⟩) (⟨0, 17857, 248775⟩) q208 (@Eq.refl Bool true)
                      have q210 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                      have q211 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q207 q209 q210
                      have q212 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q192 q211 q206
                      have q213 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                        (⟨0, 17857, 248775⟩) (⟨17857, 0, 248775⟩) rfl
                      have q214 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q176 q213 q84
                      have q215 := @RankCircuits.Cash.L.unpackD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q214 q212)
                      have q216 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨4975520, 0, 17856⟩) rfl
                      have q217 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4975520, 0, 17856⟩) (⟨0, 4975520, 17856⟩) q179 rfl
                      have q218 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 248775⟩) (⟨4975520, 0, 17856⟩) (⟨20, 0, 0⟩) q208 rfl
                      have q219 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 4975520, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                      have q220 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q217 q218 q219
                      have q221 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q215 q216 q220
                      have q222 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                        (⟨493407123140840, 0, 17856⟩) (⟨0, 4975520, 17856⟩) (⟨493407118165320, 0, 17856⟩) rfl
                      have q223 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨493407118165320, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                      have q224 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q222 q223
                      have q225 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 22321249999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                        ⟨493407118165320, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                        ⟨20, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                      have q226 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q224 q225
                      have q227 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q191 q221 q226
                      have q228 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q164 q169) q227 (@RankCircuits.Cash.Proof.both ℝ _ q167 q168 _ _ _ _ _
                        (@RankCircuits.Cash.Proof.ajs ℝ _ q167 _) (@RankCircuits.Cash.Proof.aj ℝ _ q168 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      have q229 := And.right (And.right (RankCircuits.Cash.L.Rules.abs 1))
                      have q230 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                        (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ q87 q95) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) q229
                      have q231 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Real.log 1) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q232 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q91 q231 q84
                      have q233 := RankCircuits.Cash.L.negD _ _ 4 q232 (RankCircuits.Cash.L.packD _ _ q230)
                      have q234 := @RankCircuits.Cash.L.unpackD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log |1|) 1 RankCircuits.Cash.Proof.eps))
                        (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log 1) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.eq q233
                      have q235 := @RankCircuits.Cash.Proof.epsR ℝ q2 (RankCircuits.Cash.Proof.pre (Real.log |1|) 1 RankCircuits.Cash.Proof.eps)
                      have q236 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q235 rfl
                      have q237 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q4 rfl
                      have q238 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q236 q237 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q239 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨100000000, 0, 69314718⟩) rfl
                      have q240 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩)
                        (⟨1, 0, 0⟩) rfl
                      have q241 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                      have q242 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q240 q241
                      have q243 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q171 q242)
                      have q244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q7 rfl
                      have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q179 rfl
                      have q246 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q244 q245 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q247 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q239 q246 q243
                      have q248 := @RankCircuits.Cash.L.unpackD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                        (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q247
                      have q249 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨427504694996232486039, 0, 22321249999⟩) (⟨427504694996232486039, 0, 22321249999⟩) q7 rfl
                      have q250 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨427504694996232486039, 0, 22321249999⟩) (⟨0, 493407116022480, 17856⟩) q179 rfl
                      have q251 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q249 q250 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q252 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q248 q187 q251
                      have q253 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q8))
                      have q254 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q255 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Real.log q8)
                      let q256 := RankCircuits.Cash.Proof.pre (Real.log q8) 1 RankCircuits.Cash.Proof.eps
                      have q257 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q256 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q258 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q256) q115
                      have q259 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q255 q257) (RankCircuits.Cash.Proof.normNeg _ _ _ q13 q254) q258
                      have q260 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q259 q253
                      have q261 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q256 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q262 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q122 q261 q84
                      have q263 := RankCircuits.Cash.L.negD _ _ 4 q262 (RankCircuits.Cash.L.packD _ _ q260)
                      let q264 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q256
                      have q265 := @RankCircuits.Cash.L.unpackD ℝ q2 (RankCircuits.Cash.Proof.node q120 q264) RankCircuits.Cash.Proof.Kind.eq q263
                      have q266 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q11) rfl
                      have q267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q256) rfl
                      have q268 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q266 q267 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q270 := @RankCircuits.Cash.L.linkOne ℝ q2 RankCircuits.Cash.L.Rules.realLaw
                      have q271 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨8, 0, 0⟩) rfl
                      have q272 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q7 rfl
                      have q273 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩)
                        (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                      have q274 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl
                      have q275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q7 rfl
                      have q276 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩)
                        (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                      have q277 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q7 rfl
                      have q278 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                        (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q279 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q171 q171 q194 q194 q277 q278
                      have q280 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q279 q171 q274 q194 q275 q276
                      have q281 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q280 q280 q271 q271 q272 q273
                      have q282 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨64, 0, 0⟩) rfl
                      have q283 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q7 rfl
                      have q284 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q281 q193 q282 q195 q283 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q285 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 999999⟩) rfl
                      have q286 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1000000, 0, 0⟩) rfl
                      have q287 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
                      have q288 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩)
                        (⟨6, 0, 0⟩) rfl
                      have q289 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩)
                        (⟨1, 0, 0⟩) rfl
                      have q290 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q288 q289 q84
                      have q291 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q270 q284 q285 q286 q287 q290
                      have q292 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q7 rfl
                      have q293 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                      have q294 := RankCircuits.Cash.L.posScaleD _ _ _ _ q285 q292 q293
                      have q295 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                      have q296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q7 rfl
                      have q297 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 1000000) q296
                      have q298 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q297 q292
                      have q299 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 1 1000000) q298
                      have q300 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q299 q56 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q301 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q300 (And.right (ssmall e))
                      have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q54) rfl
                      have q303 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q287 q302 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q304 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q286 q303 (RankCircuits.Cash.L.packD _ _ q301)
                      have q305 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q54 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                      have q306 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q183 q305 q84
                      have q307 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q7 rfl
                      have q308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q54) rfl
                      have q309 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q307 q308 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have q310 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q285 q309 (RankCircuits.Cash.L.negD _ _ _ q306 q304)
                      have q311 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨6, 0, 0⟩) rfl
                      have q312 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q256) rfl
                      have q313 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q179 rfl
                      have q314 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) q208 rfl
                      have q315 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                      have q316 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q313 q314 q315
                      have q317 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q264
                      have q318 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q316 q312 q317
                      have q320 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q8) q255
                      have q321 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                      have q322 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q54)
                      have q323 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q321 q322
                      have q324 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨6, 0, 0⟩)
                        (⟨0, 6, 0⟩) rfl
                      have q325 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                        (⟨0, 1, 0⟩) rfl
                      have q326 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q324 q325 q84
                      have q327 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q326 (@RankCircuits.Cash.Proof.azl ℝ q2 q264)
                      have q329 := fun (q269 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                        (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                        (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q256)) 1) =>
                        have q319 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q311 q318 q269 :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q320 q291 q323 q327 1 _ _ _ (RankCircuits.Cash.L.packD _ _ q60) q294 q310 q319
                                                                                                  (@Eq.refl Bool true) :)
                      have q330 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q256 (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
                      have q331 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 5⟩)
                        (⟨0, 1, 5⟩) rfl
                      have q332 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q176 q331 q84
                      have q333 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q332 q330 q84
                      have q334 := RankCircuits.Cash.L.negD _ _ _ q333 (RankCircuits.Cash.L.refute _ _ q329)
                      have q335 := @RankCircuits.Cash.L.unpackD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                        (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                        (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ q256)) RankCircuits.Cash.Proof.Kind.ge q334
                      have q336 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨120, 0, 0⟩) rfl
                      have q337 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨120, 0, 0⟩) (⟨0, 20, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q256) rfl
                      have q338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨120, 0, 0⟩) (⟨0, 120, 0⟩) q179 rfl
                      have q339 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨120, 0, 0⟩) (⟨0, 20, 0⟩) q208 rfl
                      have q340 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                      have q341 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q338 q339 q340
                      have q342 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ q256)
                      have q343 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q341 q337 q342
                      have q344 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q335 q336 q343
                      have q345 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q265 q268) q344 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
                        (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q256 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      have q346 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                        (⟨0, 493407116022480, 17856⟩) (⟨0, 120, 0⟩) (⟨0, 493407118165320, 17856⟩) rfl
                      have q347 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 493407118165320, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                      have q348 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q346 q347
                      let q349 := RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ q11
                      have q350 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 493407118165320, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q349
                      have q351 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q348 q350
                      have q352 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 22321249999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node
                        (RankCircuits.Cash.Proof.leaf ⟨0, 493407118165320, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                        (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q349)
                      have q353 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q351 q352
                      have q354 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q252 q345 q353
                      have q355 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q112 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q356 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q112 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      let q357 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q103
                      have q358 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q356 (@RankCircuits.Cash.Proof.azl ℝ q2 q357)
                      have q359 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q118 q102 q39 q355 q358
                      have q360 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q361 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q112) q357 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q112) (RankCircuits.Cash.Proof.leaf
                        ⟨0, 1, 0⟩ q103) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q356 q360 q84
                      have q362 := RankCircuits.Cash.L.negD _ _ 4 q361 (RankCircuits.Cash.L.packD _ _ q359)
                      have q363 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q112) rfl
                      have q364 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q103) (@Eq.refl Bool true)
                      let q365 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q103
                      have q366 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q363 q364 (@RankCircuits.Cash.Proof.aj ℝ q2 q113 q365)
                      have q367 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q151 q366 q362
                      have q368 := @RankCircuits.Cash.L.unpackD ℝ q2 (RankCircuits.Cash.Proof.node q113 q365) RankCircuits.Cash.Proof.Kind.eq q367
                      have q369 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q112) rfl
                      have q370 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q103) rfl
                      let q371 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q112
                      have q372 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q369 q370 (@RankCircuits.Cash.Proof.aj ℝ q2 q371 q107)
                      have q373 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q354 (RankCircuits.Cash.Proof.heqMul _ _ _ q368 q372) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q371 q107 _ _ _
                        (@RankCircuits.Cash.Proof.aj ℝ _ _ q371) (@RankCircuits.Cash.Proof.left1 ℝ _ _ q349 q107 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q349 q107) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      have q374 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q234 q238) q373 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                        (@RankCircuits.Cash.Proof.right1 ℝ _ _ q371 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q371) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                        (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      have q375 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                        (⟨493407118165320, 0, 17856⟩) (⟨0, 493407118165320, 17856⟩) rfl
                      have q376 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                        (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
                      have q377 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q375 q376 q84
                      have q378 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q377 (@RankCircuits.Cash.Proof.azr ℝ q2 q168)
                      let q379 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log 1) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q349 q107)
                      have q380 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q378 (@RankCircuits.Cash.Proof.aj ℝ q2 q168 q379)
                      have q381 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 427504694996232486039, 22321249999⟩) (⟨427504694996232486039, 0, 22321249999⟩) rfl
                      have q382 := @RankCircuits.Cash.Proof.aj ℝ q2 q167 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log |1|) 1 RankCircuits.Cash.Proof.eps))
                      let q383 := RankCircuits.Cash.Proof.node q167 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log |1|) 1 RankCircuits.Cash.Proof.eps))
                      have q384 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q382 (@RankCircuits.Cash.Proof.aj ℝ q2 q383 q371)
                      let q385 := RankCircuits.Cash.Proof.node q383 q371
                      have q386 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q381 q384 (@RankCircuits.Cash.Proof.azl ℝ q2 q385)
                      let q387 := RankCircuits.Cash.Proof.node q168 q379
                      have q388 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q386 q380 (@RankCircuits.Cash.Proof.aj ℝ q2 q385 q387)
                      have q389 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q228 q374 q388
                      have q390 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q112 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                      have q391 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q18 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                      have q392 := @RankCircuits.Cash.Proof.both ℝ _ q25 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log |1|) 1 RankCircuits.Cash.Proof.eps)) q167 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                        (RankCircuits.Cash.Proof.pre (Real.log |1|) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q391 q95 q84
                      have q393 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q392 q390 q84
                      have q394 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q114 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                      have q395 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q11 (⟨0, 20, 0⟩) (⟨20, 0, 0⟩) rfl
                      have q396 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q395 q105 q84
                      have q397 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log 1) 1 RankCircuits.Cash.Proof.eps))
                      have q398 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q396 q397
                      have q399 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log 1) 1 RankCircuits.Cash.Proof.eps))
                      have q400 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q394 q398 q399
                      have q401 := @RankCircuits.Cash.Proof.both ℝ _ q147 q148 q385 q387 RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log 1) 1 RankCircuits.Cash.Proof.eps))
                        (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log 1) 1 RankCircuits.Cash.Proof.eps)) q393 q400 q399
                      have q403 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Real.log 1) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q405 := fun (q1 : ¬|1| ≤ U e) => have q81 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q80 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q86 := (RankCircuits.Cash.L.negD _ _ 1 q85
                        (RankCircuits.Cash.L.packD _ _ q81) :); have q99 := (fun (q28 : RankCircuits.Cash.L.D q33 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q34 q88 q90 q93 _ _ 2 5 (RankCircuits.Cash.L.refute _ _ q74) q94 q86
                        (RankCircuits.Cash.L.negD _ _ _ q97 q28) (@Eq.refl Bool true) :); have q100 := (@RankCircuits.Cash.L.unpackD ℝ q2 q33 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q99) :);
                        have q101 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q22 q27) q100 (@RankCircuits.Cash.Proof.left0 ℝ _ q25 _ q33 _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ q32 q25 _ _
                        (@RankCircuits.Cash.Proof.aj ℝ _ q25 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q32)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                        have q150 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q101 q138 q149 :);
                        have q402 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q150 q389 q401 :);
                        have q404 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q6 q402 q403 :); (RankCircuits.Cash.Proof.hfalse q404 :)
                      exact Classical.byContradiction q405)
    · exact T.center_le _ _
  have b : 1 + e.s ^ 50 ≤ 2 := by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := e.s
                                   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                   let q6 := RankCircuits.Cash.Proof.pre q2 50 RankCircuits.Cash.Proof.eps
                                   let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                   let q8 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps
                                   let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                   have q10 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q7
                                   have q11 := @RankCircuits.Cash.L.linkOne ℝ q5 RankCircuits.Cash.L.Rules.realLaw
                                   have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q13 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.azl ℝ q5 q7)
                                   have q14 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl
                                   have q15 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                                   have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q15) rfl
                                   have q17 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q16
                                   have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q15) rfl
                                   have q19 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q17 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q18
                                   have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q15) rfl
                                   have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q20
                                   have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 6 q15) rfl
                                   have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q21 q22
                                   have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 12 12 q15) rfl
                                   have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q23 q24
                                   have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 24 1 q15) rfl
                                   have q27 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q25 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q26
                                   have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 25 25 q15) rfl
                                   have q29 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q27 q28
                                   have q30 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q7
                                   have q31 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q29 q30
                                   have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                   have q33 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) q32
                                   have q34 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q35 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q7
                                   have q36 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q7 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps)
                                     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q7) q34 q35
                                   have q37 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q31 q33 q36
                                   have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q40 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                                   have q41 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q12 q39 q40
                                   have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q44 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q45 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q43 q44 q40
                                   have q49 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                                   have q50 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                   have q51 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q52 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                   have q53 := RankCircuits.Cash.L.log2Upper _ _ q50 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q51 q52)
                                   have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q15 rfl
                                   have q55 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q55 rfl
                                   have q57 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q54 q56 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                   have q58 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q49 q57 (RankCircuits.Cash.L.packD _ _ q53)
                                   have q59 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                     (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q58
                                   have q60 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨427504694996232486039, 0, 8928499999⟩) rfl
                                   have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨427504694996232486039, 0, 8928499999⟩) (⟨427504694996232486039, 0, 8928499999⟩) q15 rfl
                                   have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨427504694996232486039, 0, 8928499999⟩) (⟨0, 1233517790056200, 17856⟩) q55 rfl
                                   have q63 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q61 q62 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                   have q64 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q59 q60 q63
                                   have q65 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 17856⟩) rfl
                                   have q66 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                   have q67 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl
                                   have q68 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨15625, 0, 0⟩) rfl
                                   have q69 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q69 rfl
                                   have q71 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q71 (@Eq.refl Bool true)
                                   have q73 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                   have q74 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q75 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q50 q66 q67 q68 q70 q72 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q73 q74) (@Eq.refl Bool true)
                                   have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q55 rfl
                                   have q77 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q77 (@Eq.refl Bool true)
                                   have q79 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q80 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q78 q76 q79
                                   have q81 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q65 q80 (RankCircuits.Cash.L.packD _ _ q75)
                                   have q82 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q81
                                   have q83 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨50, 0, 0⟩) rfl
                                   have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨50, 0, 0⟩) (⟨0, 12438800, 17856⟩) q55 rfl
                                   have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (⟨50, 0, 0⟩) q77 rfl
                                   have q86 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 12438800, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q87 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q85 q84 q86
                                   have q88 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q82 q83 q87
                                   have q89 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     (⟨0, 1233517790056200, 17856⟩) (⟨0, 12438800, 17856⟩) (⟨0, 1233517802495000, 17856⟩) rfl
                                   have q90 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 8928499999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩
                                     (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q91 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 8928499999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                     ⟨50, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf
                                     ⟨0, 1233517802495000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q92 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q90 q89 q91
                                   have q93 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q64 q88 q92
                                   let q95 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 25 RankCircuits.Cash.Proof.eps)
                                   let q96 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q95) 1 RankCircuits.Cash.Proof.eps
                                   let q97 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q96
                                   let q98 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 24 RankCircuits.Cash.Proof.eps)
                                   let q99 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q98) 1 RankCircuits.Cash.Proof.eps
                                   let q100 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                   let q101 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q100
                                   let q102 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q101) 1 RankCircuits.Cash.Proof.eps
                                   let q103 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q102
                                   let q104 := RankCircuits.Cash.Proof.node q97 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q99) q103)
                                   have q105 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q98
                                   have q106 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q101
                                   have q107 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q95
                                   let q108 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q99
                                   let q109 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q102
                                   have q110 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q111 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q102 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q112 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q110 q111 q40
                                   have q113 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q112 (@RankCircuits.Cash.Proof.azr ℝ q5 q97)
                                   have q114 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q105 q106 q107 q26 (@RankCircuits.Cash.Proof.aj ℝ q5 q108 q109) q113
                                   let q118 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 12 RankCircuits.Cash.Proof.eps)
                                   let q120 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 6 RankCircuits.Cash.Proof.eps)
                                   let q122 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 3 RankCircuits.Cash.Proof.eps)
                                   let q124 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps)
                                   have q125 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q40
                                   have q126 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q125 (@RankCircuits.Cash.Proof.azr ℝ q5 q101)
                                   have q127 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q126 (And.left (ssmall e))
                                   have q129 := fun (q123 : RankCircuits.Cash.L.D q124 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q16 1 1 _ (RankCircuits.Cash.L.packD _ _ q127) (RankCircuits.Cash.L.packD _ _ q127) q123 rfl
                                   have q131 := fun (q121 : RankCircuits.Cash.L.D q122 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q18 _ 1 _ (RankCircuits.Cash.L.refute _ _ q129) (RankCircuits.Cash.L.packD _ _ q127) q121 rfl
                                   have q133 := fun (q119 : RankCircuits.Cash.L.D q120 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _ (RankCircuits.Cash.L.refute _ _ q131) (RankCircuits.Cash.L.refute _ _ q131) q119 rfl
                                   have q135 := fun (q117 : RankCircuits.Cash.L.D q118 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q22 _ _ _ (RankCircuits.Cash.L.refute _ _ q133) (RankCircuits.Cash.L.refute _ _ q133) q117 rfl
                                   have q137 := fun (q116 : RankCircuits.Cash.L.D q98 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q24 _ _ _ (RankCircuits.Cash.L.refute _ _ q135) (RankCircuits.Cash.L.refute _ _ q135) q116 rfl
                                   have q139 := fun (q115 : RankCircuits.Cash.L.D q95 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ 1 _ (RankCircuits.Cash.L.refute _ _ q137) (RankCircuits.Cash.L.packD _ _ q127) q115 rfl
                                   have q140 := @RankCircuits.Cash.L.weaken ℝ _ q95 1 3 rfl (RankCircuits.Cash.L.refute _ _ q139)
                                   have q142 := fun (q94 : RankCircuits.Cash.L.D q104 3) => RankCircuits.Cash.L.orClash _ _ _ _ q114 q140 q94
                                   have q143 := @RankCircuits.Cash.L.unpackD ℝ q5 q104 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q142)
                                   have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q96) (@Eq.refl Bool true)
                                   have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q99) rfl
                                   have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q102) rfl
                                   have q147 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q145 q146 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                   let q148 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q96
                                   let q149 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q99
                                   let q150 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q102
                                   have q151 := @RankCircuits.Cash.Proof.aj ℝ q5 q148 (RankCircuits.Cash.Proof.node q149 q150)
                                   have q152 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q144 q147 q151
                                   let q154 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q122) 1 RankCircuits.Cash.Proof.eps
                                   let q155 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q154
                                   let q156 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q124) 1 RankCircuits.Cash.Proof.eps
                                   let q157 := RankCircuits.Cash.Proof.node q155 (RankCircuits.Cash.Proof.node q103 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q156))
                                   have q158 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q124
                                   have q159 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q122
                                   let q160 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q156
                                   have q161 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q156 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q162 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q111 q161 q40
                                   have q163 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q162 (@RankCircuits.Cash.Proof.azr ℝ q5 q155)
                                   have q164 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q158 q106 q159 q18 (@RankCircuits.Cash.Proof.ajs ℝ q5 q160 q109) q163
                                   have q165 := @RankCircuits.Cash.L.weaken ℝ _ q122 1 3 rfl (RankCircuits.Cash.L.refute _ _ q131)
                                   have q167 := fun (q153 : RankCircuits.Cash.L.D q157 3) => RankCircuits.Cash.L.orClash _ _ _ _ q164 q165 q153
                                   have q168 := @RankCircuits.Cash.L.unpackD ℝ q5 q157 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q167)
                                   have q169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q154) (@Eq.refl Bool true)
                                   have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q102) rfl
                                   have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q156) rfl
                                   have q172 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q170 q171 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                   let q173 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q154
                                   let q174 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q156
                                   have q175 := @RankCircuits.Cash.Proof.aj ℝ q5 q173 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q102) q174)
                                   have q176 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q169 q172 q175
                                   have q177 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q102 (⟨2, 0, 0⟩) (⟨16, 0, 0⟩) (⟨18, 0, 0⟩) rfl
                                   let q178 := RankCircuits.Cash.Proof.leaf ⟨18, 0, 0⟩ q102
                                   have q179 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q177 (@RankCircuits.Cash.Proof.aj ℝ q5 q178 q174)
                                   let q180 := RankCircuits.Cash.Proof.node q178 q174
                                   have q181 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q179 (@RankCircuits.Cash.Proof.aj ℝ q5 q149 q180)
                                   let q182 := RankCircuits.Cash.Proof.node q148 q173
                                   let q183 := RankCircuits.Cash.Proof.node q149 q180
                                   have q184 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q148 q173) q181 (@RankCircuits.Cash.Proof.aj ℝ q5 q182 q183)
                                   have q185 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q143 q152) (RankCircuits.Cash.Proof.heqMul _ _ _ q168 q176) q184
                                   have q186 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                                   have q187 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                   have q188 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q189 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q187 q188
                                   have q190 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q50 q189)
                                   have q191 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q192 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q187 q191 q40
                                   have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q15 rfl
                                   have q194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q55 rfl
                                   have q195 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q193 q194 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                   have q196 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q186 q195 (RankCircuits.Cash.L.negD _ _ 1 q192 q190)
                                   have q197 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                   have q198 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q43 q197 q40
                                   have q199 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                     (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                     (RankCircuits.Cash.L.negD _ _ _ q198 q196)
                                   have q200 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨427504694996232486039, 0, 8928499999⟩) (⟨0, 427504694996232486039, 8928499999⟩) q15 rfl
                                   have q201 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨427504694996232486039, 0, 8928499999⟩) (⟨1233517807852100, 0, 17856⟩) q55 rfl
                                   have q202 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q200 q201 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                   have q203 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q199 q60 q202
                                   have q204 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q185 q203 (@RankCircuits.Cash.Proof.left0 ℝ _ q182 q183 _ _ _
                                     (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q182 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q182 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q183))
                                   have q205 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨427504694996232486039, 0, 8928499999⟩) (⟨0, 427504694996232486039, 8928499999⟩) rfl
                                   have q206 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q207 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q205 q206
                                   have q208 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     (⟨0, 1233517802495000, 17856⟩) (⟨1233517807852100, 0, 17856⟩) (⟨300, 0, 0⟩) rfl
                                   have q209 := @RankCircuits.Cash.Proof.aj ℝ q5 q182 (RankCircuits.Cash.Proof.leaf ⟨300, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q210 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q208 q209
                                   let q211 := RankCircuits.Cash.Proof.node q182 (RankCircuits.Cash.Proof.leaf ⟨300, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q212 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q211
                                   have q213 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q207 q210 q212
                                   let q214 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q211
                                   have q215 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q213 (@RankCircuits.Cash.Proof.aj ℝ q5 q214 q183)
                                   have q216 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q93 q204 q215
                                   have q217 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl
                                   have q218 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q96 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have q219 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q96 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                   let q220 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q96
                                   have q221 := @RankCircuits.Cash.Proof.left0 ℝ _ q148 q9 q220 RankCircuits.Cash.Proof.z q9 q219 (@RankCircuits.Cash.Proof.azl ℝ q5 q9)
                                   have q222 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q107 q10 q28 q218 q221
                                   have q223 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q224 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q219 q223 q40
                                   have q225 := RankCircuits.Cash.L.negD _ _ 4 q224 (RankCircuits.Cash.L.packD _ _ q222)
                                   have q226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q96) rfl
                                   have q227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
                                   let q228 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q8
                                   have q229 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q226 q227 (@RankCircuits.Cash.Proof.aj ℝ q5 q97 q228)
                                   have q230 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q217 q229 q225
                                   have q231 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q97 q228) RankCircuits.Cash.Proof.Kind.eq q230
                                   have q232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q96) rfl
                                   have q233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
                                   let q234 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                   have q235 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q232 q233 (@RankCircuits.Cash.Proof.aj ℝ q5 q220 q234)
                                   have q236 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q120
                                   have q237 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q118
                                   let q238 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q120) 1 RankCircuits.Cash.Proof.eps
                                   have q239 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q238 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have q240 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q238 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                   let q241 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q118) 1 RankCircuits.Cash.Proof.eps
                                   let q242 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q241
                                   have q243 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q240 (@RankCircuits.Cash.Proof.azr ℝ q5 q242)
                                   have q244 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q236 q237 q22 q239 q243
                                   have q245 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q244)
                                   have q246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q241) (@Eq.refl Bool true)
                                   have q247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q238) (@Eq.refl Bool true)
                                   let q248 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q238
                                   have q249 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q241) q248
                                   have q250 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q246 q247 q249
                                   have q251 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q241 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have q252 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q241 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have q253 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q241) q108 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q241) RankCircuits.Cash.Proof.z q108 q252
                                     (@RankCircuits.Cash.Proof.azl ℝ q5 q108)
                                   have q254 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q237 q105 q24 q251 q253
                                   have q255 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q256 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q252 q255 q40
                                   have q257 := RankCircuits.Cash.L.negD _ _ 4 q256 (RankCircuits.Cash.L.packD _ _ q254)
                                   have q258 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q241) rfl
                                   have q259 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q99) rfl
                                   let q260 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q99
                                   have q261 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q258 q259 (@RankCircuits.Cash.Proof.aj ℝ q5 q242 q260)
                                   have q262 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q217 q261 q257
                                   have q263 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q242 q260) RankCircuits.Cash.Proof.Kind.eq q262
                                   have q264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q241) rfl
                                   have q265 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q99) rfl
                                   let q266 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q99
                                   have q267 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q241) q266
                                   have q268 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q264 q265 q267
                                   have q269 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q245 q250) (RankCircuits.Cash.Proof.heqMul _ _ _ q263 q268) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q248 _ q266 _
                                     (@RankCircuits.Cash.Proof.right0 ℝ _ _ q266 _ _ q266 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q241 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q266))
                                     (@RankCircuits.Cash.Proof.aj ℝ _ q266 q248))
                                   have q270 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q231 q235) q269 (@RankCircuits.Cash.Proof.left1 ℝ _ q220 q234 _ _ _
                                     (@RankCircuits.Cash.Proof.right0 ℝ _ q266 q248 q234 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q234 q266) (@RankCircuits.Cash.Proof.aj ℝ _ _ q248)) (@RankCircuits.Cash.Proof.aj ℝ _ q220 _))
                                   have q271 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q154 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have q272 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q154 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                   let q273 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q238
                                   have q274 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q272 (@RankCircuits.Cash.Proof.azl ℝ q5 q273)
                                   have q275 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q159 q236 q20 q271 q274
                                   have q276 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q238 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q277 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q154) q273 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q154) (RankCircuits.Cash.Proof.leaf
                                     ⟨0, 1, 0⟩ q238) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q272 q276 q40
                                   have q278 := RankCircuits.Cash.L.negD _ _ 4 q277 (RankCircuits.Cash.L.packD _ _ q275)
                                   have q279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q154) rfl
                                   have q280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q238) rfl
                                   let q281 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q238
                                   have q282 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q279 q280 (@RankCircuits.Cash.Proof.aj ℝ q5 q155 q281)
                                   have q283 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q217 q282 q278
                                   have q284 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q155 q281) RankCircuits.Cash.Proof.Kind.eq q283
                                   have q285 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q154) rfl
                                   have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨16, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q238) rfl
                                   let q287 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q154
                                   let q288 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q238
                                   have q289 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q285 q286 (@RankCircuits.Cash.Proof.aj ℝ q5 q287 q288)
                                   have q291 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl
                                   have q292 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q15 rfl
                                   have q293 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                   have q294 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl
                                   have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q15 rfl
                                   have q296 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                   have q297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q15 rfl
                                   have q298 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have q299 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q50 q50 q67 q67 q297 q298
                                   have q300 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q299 q50 q294 q67 q295 q296
                                   have q301 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q300 q300 q291 q291 q292 q293
                                   have q302 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨64, 0, 0⟩) rfl
                                   have q303 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q15 rfl
                                   have q304 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q301 q66 q302 q68 q303 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                   have q305 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999⟩) rfl
                                   have q306 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1000000, 0, 0⟩) rfl
                                   have q307 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                                   have q308 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                   have q309 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q310 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q309 q308 q40
                                   have q311 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q11 q304 q305 q306 q307 q310
                                   have q312 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                   have q313 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q101 (RankCircuits.Cash.Proof.leaf
                                     ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q101 q312 (@RankCircuits.Cash.Proof.azl ℝ q5 q101)
                                   have q314 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q15 rfl
                                   have q315 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                   have q316 := RankCircuits.Cash.L.posScaleD _ _ _ _ q305 q314 q315
                                   have q317 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                   have q318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q15 rfl
                                   have q319 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 1000000) q318
                                   have q320 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q319 q314
                                   have q321 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 1000000) q320
                                   have q322 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q100 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q323 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q322
                                   have q324 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q100)
                                   have q325 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q321 q323 q324
                                   have q326 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q325 (And.right (ssmall e))
                                   have q327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q100) rfl
                                   have q328 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q307 q327 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                   have q329 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q306 q328 (RankCircuits.Cash.L.packD _ _ q326)
                                   have q330 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q100 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                   have q331 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q43 q330 q40
                                   have q332 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q15 rfl
                                   have q333 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q100) rfl
                                   have q334 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q101
                                   have q335 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q332 q333 q334
                                   have q336 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q305 q335 (RankCircuits.Cash.L.negD _ _ _ q331 q329)
                                   have q337 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                   have q338 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q339 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q338 q337 q40
                                   have q340 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q339 (@RankCircuits.Cash.Proof.azl ℝ q5 q109)
                                   have q342 := fun (q290 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                     (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q109) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q106 q311 q313 q340 1 _ _ _
                                     (RankCircuits.Cash.L.packD _ _ q127) q316 q336 q290 (@Eq.refl Bool true)
                                   have q343 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q344 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q339 q343 q40
                                   have q345 := RankCircuits.Cash.L.negD _ _ _ q344 (RankCircuits.Cash.L.refute _ _ q342)
                                   have q346 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                     (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q103) RankCircuits.Cash.Proof.Kind.ge q345
                                   have q347 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q102) rfl
                                   have q348 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨50, 0, 0⟩) (⟨0, 300, 0⟩) q55 rfl
                                   have q349 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) q77 rfl
                                   have q350 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 300, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q351 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q349 q348 q350
                                   have q352 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 300, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ q102)
                                   have q353 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q351 q347 q352
                                   have q354 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q346 q83 q353
                                   have q355 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q102 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have q356 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q102 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have q357 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q102) q160 q150 RankCircuits.Cash.Proof.z q160 q356 (@RankCircuits.Cash.Proof.azl ℝ q5 q160)
                                   have q358 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q106 q158 q16 q355 q357
                                   have q359 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q156 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q360 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q356 q359 q40
                                   have q361 := RankCircuits.Cash.L.negD _ _ 4 q360 (RankCircuits.Cash.L.packD _ _ q358)
                                   have q362 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q102) rfl
                                   have q363 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q156) rfl
                                   have q364 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q362 q363 (@RankCircuits.Cash.Proof.aj ℝ _ q109 _)
                                   have q365 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q217 q364 q361
                                   have q366 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q109 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q156)) RankCircuits.Cash.Proof.Kind.eq q365
                                   have q367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q102) rfl
                                   have q368 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨32, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q156) rfl
                                   have q369 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q367 q368 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                   have q370 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q102 (⟨0, 50, 0⟩) (⟨32, 0, 0⟩) (⟨0, 18, 0⟩) rfl
                                   let q371 := RankCircuits.Cash.Proof.leaf ⟨0, 18, 0⟩ q102
                                   let q372 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q156
                                   have q373 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q370 (@RankCircuits.Cash.Proof.aj ℝ q5 q371 q372)
                                   let q374 := RankCircuits.Cash.Proof.node q371 q372
                                   have q375 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 300, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q374
                                   have q376 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q373 q375
                                   have q377 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q354 (RankCircuits.Cash.Proof.heqMul _ _ _ q366 q369) q376
                                   have q378 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q284 q289) q377 (@RankCircuits.Cash.Proof.both ℝ _ q287 q288 _ q374 _ _ _
                                     (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q287 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q287 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q288 q374)
                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                   let q379 := RankCircuits.Cash.Proof.node q220 q287
                                   have q380 := @RankCircuits.Cash.Proof.aj ℝ q5 q379 (RankCircuits.Cash.Proof.leaf ⟨0, 300, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q381 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q220 q287) q380
                                   let q382 := RankCircuits.Cash.Proof.node q379 (RankCircuits.Cash.Proof.leaf ⟨0, 300, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q383 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q382
                                   have q384 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q381 q383
                                   have q385 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q238 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                   have q386 := @RankCircuits.Cash.Proof.right0 ℝ _ q288 q374 q248 RankCircuits.Cash.Proof.z q374 q385 (@RankCircuits.Cash.Proof.azl ℝ q5 q374)
                                   let q387 := RankCircuits.Cash.Proof.node q234 q266
                                   have q388 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q386 (@RankCircuits.Cash.Proof.aj ℝ q5 q387 q374)
                                   let q389 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q382
                                   let q390 := RankCircuits.Cash.Proof.node q387 q374
                                   have q391 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q384 q388 (@RankCircuits.Cash.Proof.aj ℝ q5 q389 q390)
                                   have q392 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q270 q378 q391
                                   have q393 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) rfl
                                   have q394 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q154 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                   have q395 := @RankCircuits.Cash.Proof.both ℝ _ q148 q173 q220 q287 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q219 q394 q40
                                   have q396 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     (⟨300, 0, 0⟩) (⟨0, 300, 0⟩) rfl
                                   have q397 := @RankCircuits.Cash.Proof.both ℝ _ q182 (RankCircuits.Cash.Proof.leaf ⟨300, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q379 (RankCircuits.Cash.Proof.leaf ⟨0, 300, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q395 q396 q40
                                   have q398 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q393 q397 q40
                                   have q399 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q99 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                   have q400 := @RankCircuits.Cash.Proof.right1 ℝ _ q234 q266 q149 RankCircuits.Cash.Proof.z q234 q399 (@RankCircuits.Cash.Proof.azr ℝ q5 q234)
                                   have q401 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q102 (⟨18, 0, 0⟩) (⟨0, 18, 0⟩) rfl
                                   have q402 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q156 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                   have q403 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q401 q402 q40
                                   have q404 := @RankCircuits.Cash.Proof.both ℝ _ q149 q180 q387 q374 q234 RankCircuits.Cash.Proof.z q234 q400 q403 (@RankCircuits.Cash.Proof.azr ℝ q5 q234)
                                   have q405 := @RankCircuits.Cash.Proof.both ℝ _ q214 q183 q389 q390 RankCircuits.Cash.Proof.z q234 q234 q398 q404 (@RankCircuits.Cash.Proof.azl ℝ q5 q234)
                                   have q406 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q216 q392 q405
                                   have q408 := fun (q1 : ¬1 + q2 ^ 50 ≤ 2) => have q38 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q37 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                     have q42 := (RankCircuits.Cash.L.negD _ _ 1 q41 (RankCircuits.Cash.L.packD _ _ q38) :); have q47 := (fun (q4 : RankCircuits.Cash.L.D q9 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q10 q11 q13
                                     (@RankCircuits.Cash.Proof.azr ℝ q5 q9) _ 1 1 _ (@RankCircuits.Cash.L.topD ℝ q5 q7) (RankCircuits.Cash.L.packD _ _ q14) (RankCircuits.Cash.L.negD _ _ 2 q45 q42) q4 rfl :);
                                     have q48 := (@RankCircuits.Cash.L.unpackD ℝ q5 q9 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q47) :);
                                     have q407 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q48 q406 q223 :); (RankCircuits.Cash.Proof.hfalse q407 :)
                                   exact Classical.byContradiction q408)
  unfold Rx over
  refine (mul_le_mul b a (radius_nonneg _) (by norm_num)).trans ?_
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := e.s
   let q4 := q3⁻¹
   let q5 := 2 * (q4 * U e)
   let q7 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q8 := RankCircuits.Cash.Proof.pre q4 25 RankCircuits.Cash.Proof.eps
   let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
   let q10 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q9) 1 RankCircuits.Cash.Proof.eps
   let q11 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   let q12 := RankCircuits.Cash.Proof.pre q4 21 RankCircuits.Cash.Proof.eps
   let q13 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q12
   let q14 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q13) 1 RankCircuits.Cash.Proof.eps
   let q15 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   have q16 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q13
   have q17 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q9
   have q19 := @RankCircuits.Cash.Proof.epsL ℝ q7 RankCircuits.Cash.Proof.eps
   have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 24 1 q19) rfl
   let q22 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 24 RankCircuits.Cash.Proof.eps)
   have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 12 12 q19) rfl
   let q25 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 12 RankCircuits.Cash.Proof.eps)
   have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 6 6 q19) rfl
   let q28 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 6 RankCircuits.Cash.Proof.eps)
   have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 3 3 q19) rfl
   let q31 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 3 RankCircuits.Cash.Proof.eps)
   have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 1 q19) rfl
   let q34 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 2 RankCircuits.Cash.Proof.eps)
   have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q19) rfl
   have q37 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q7 q3)
   let q43 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   have q44 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q45 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q44
   have q46 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
   have q47 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) q45 q46
   have q49 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ q7) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (ssmall e))
   have q50 := RankCircuits.Cash.L.negD _ _ 1 q44 (RankCircuits.Cash.L.packD _ _ q49)
   have q52 := fun (q42 : q3 ≤ 0) => have q48 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q47 q42 :); have q51 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q48) q50 :);
     (RankCircuits.Cash.L.botD _ q51 :)
   have q53 := fun (q36 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps)) 6) => have q41 := (fun (q38 : 0 < q3⁻¹) =>
     have q39 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q3 q3 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)
     (@RankCircuits.Cash.Proof.normAtom ℝ _ q3) (@RankCircuits.Cash.Proof.normAtom ℝ _ q4)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _))
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) q38 :); have q40 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q39) q36 :); (RankCircuits.Cash.L.botD _ q40 :) :); (Or.elim (And.left (And.right q37)) q41 q52 :)
   have q55 := fun (q33 : RankCircuits.Cash.L.D q34 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q35 _ _ _ (RankCircuits.Cash.L.refute _ _ q53) (RankCircuits.Cash.L.refute _ _ q53) q33 rfl
   have q57 := fun (q30 : RankCircuits.Cash.L.D q31 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q32 _ _ _ (RankCircuits.Cash.L.refute _ _ q55) (RankCircuits.Cash.L.refute _ _ q53) q30 rfl
   have q59 := fun (q27 : RankCircuits.Cash.L.D q28 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q29 _ _ _ (RankCircuits.Cash.L.refute _ _ q57) (RankCircuits.Cash.L.refute _ _ q57) q27 rfl
   have q61 := fun (q24 : RankCircuits.Cash.L.D q25 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ _ _ (RankCircuits.Cash.L.refute _ _ q59) (RankCircuits.Cash.L.refute _ _ q59) q24 rfl
   have q63 := fun (q21 : RankCircuits.Cash.L.D q22 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q23 _ _ _ (RankCircuits.Cash.L.refute _ _ q61) (RankCircuits.Cash.L.refute _ _ q61) q21 rfl
   have q65 := fun (q18 : RankCircuits.Cash.L.D q9 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _ (RankCircuits.Cash.L.refute _ _ q63) (RankCircuits.Cash.L.refute _ _ q53) q18 rfl
   have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 4 1 q19) rfl
   have q67 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q4 2 q34 _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q4 1 _ q34 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 _
     (@RankCircuits.Cash.Proof.normAtom ℝ q7 q4)) q35) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q4 _ _ _ 2 2 q19) rfl)) (@RankCircuits.Cash.Proof.normAtom ℝ q7 q4) q66
   have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 5 5 q19) rfl
   have q69 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q67 q68
   have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 10 10 q19) rfl
   have q71 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q69 q70
   have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 20 q19) rfl
   have q73 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q4) q71 q72
   have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q7 q12) rfl
   have q75 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q7 2) q73 q74
   have q76 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q4 2 q34 _ q31 (@RankCircuits.Cash.Proof.powDouble ℝ _ q4 1 _ q34 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 _
     (@RankCircuits.Cash.Proof.normAtom ℝ q7 q4)) q35) (@RankCircuits.Cash.Proof.normAtom ℝ q7 q4) q32) q29
   have q77 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q76 q26
   have q78 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q77 q23
   have q79 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q78 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q4) q20
   have q80 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q81 := RankCircuits.Cash.Proof.normSub q5 _ _ _ _ q75 (RankCircuits.Cash.Proof.normNeg _ _ _ q79 q80) (@RankCircuits.Cash.Proof.ajs ℝ _ q13 _)
   have q83 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q84 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q12 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q85 := @RankCircuits.Cash.Proof.azl ℝ q7 RankCircuits.Cash.Proof.z
   have q86 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q83 q84 q85
   have q88 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q12 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q89 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q80 q88 q85
   have q90 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q13 q9 RankCircuits.Cash.Proof.z q13 q83 (@RankCircuits.Cash.Proof.azl ℝ q7 q13)
   have q91 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q92 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   have q93 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q91 (@RankCircuits.Cash.Proof.azl ℝ q7 q92)
   have q94 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl
   have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q12) rfl
   have q96 := RankCircuits.Cash.L.posScaleD _ _ _ _ q94 q95 (@RankCircuits.Cash.L.topD ℝ _ _)
   have q97 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q98 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q99 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q97 q98 q85
   let q103 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   have q105 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨100000000, 0, 69314718⟩) rfl
   have q106 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q107 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q108 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
   have q109 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q107 q108
   have q110 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q106 q109)
   have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q19 rfl
   have q112 := @RankCircuits.Cash.Proof.epsR ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q112 rfl
   have q114 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q111 q113 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q115 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q105 q114 q110
   have q116 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q115
   have q117 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨675428062414520841723, 0, 178569999999⟩) rfl
   have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨675428062414520841723, 0, 178569999999⟩) (⟨675428062414520841723, 0, 178569999999⟩) q19 rfl
   have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨675428062414520841723, 0, 178569999999⟩) (⟨0, 97443670285170, 17856⟩) q112 rfl
   have q120 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q118 q119 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q121 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q116 q117 q120
   have q122 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl
   let q123 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 10 RankCircuits.Cash.Proof.eps)
   have q124 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q123
   let q125 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 20 RankCircuits.Cash.Proof.eps)
   have q126 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q125
   let q127 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q123) 1 RankCircuits.Cash.Proof.eps
   have q128 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q127 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q129 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q127 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q130 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q125) 1 RankCircuits.Cash.Proof.eps
   let q131 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q130
   have q132 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q129 (@RankCircuits.Cash.Proof.azl ℝ q7 q131)
   have q133 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q124 q126 q70 q128 q132
   have q134 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q130 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q135 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q129 q134 q85
   have q136 := RankCircuits.Cash.L.negD _ _ 4 q135 (RankCircuits.Cash.L.packD _ _ q133)
   have q137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q127) (@Eq.refl Bool true)
   have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q130) rfl
   let q139 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q127
   let q140 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q130
   have q141 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q137 q138 (@RankCircuits.Cash.Proof.aj ℝ q7 q139 q140)
   have q142 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q122 q141 q136
   have q143 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q139 q140) RankCircuits.Cash.Proof.Kind.eq q142
   have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q127) rfl
   have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q130) rfl
   have q146 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q127) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q130)
   have q147 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q144 q145 q146
   have q148 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q3))
   have q149 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Real.log q3)
   let q150 := RankCircuits.Cash.Proof.pre (Real.log q3) 1 RankCircuits.Cash.Proof.eps
   have q151 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q150 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q152 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Real.log q4)
   let q153 := RankCircuits.Cash.Proof.pre (Real.log q4) 1 RankCircuits.Cash.Proof.eps
   have q154 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q153 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q155 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q150
   let q156 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q153
   have q157 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q149 q151) (RankCircuits.Cash.Proof.normNeg _ _ _ q152 q154) (@RankCircuits.Cash.Proof.ajs ℝ q7 q155 q156)
   have q158 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q157 q148
   have q159 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q153 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q160 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q150 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q161 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q159 q160 q85
   have q162 := RankCircuits.Cash.L.negD _ _ 4 q161 (RankCircuits.Cash.L.packD _ _ q158)
   let q163 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q153
   let q164 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q150
   have q165 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q163 q164) RankCircuits.Cash.Proof.Kind.eq q162
   have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q153) rfl
   have q167 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q150) rfl
   have q168 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q166 q167 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q169 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q143 q147) (RankCircuits.Cash.Proof.heqMul _ _ _ q165 q168) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q170 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q121 q169 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q171 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q28
   have q172 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q25
   let q173 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q28) 1 RankCircuits.Cash.Proof.eps
   have q174 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q173 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q175 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q173 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q176 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q25) 1 RankCircuits.Cash.Proof.eps
   let q177 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q176
   have q178 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q175 (@RankCircuits.Cash.Proof.azr ℝ q7 q177)
   have q179 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q171 q172 q26 q174 q178
   have q180 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q179)
   have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q176) (@Eq.refl Bool true)
   have q182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q173) (@Eq.refl Bool true)
   let q183 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q176
   let q184 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q173
   have q185 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q181 q182 (@RankCircuits.Cash.Proof.aj ℝ q7 q183 q184)
   have q186 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1, 0, 17856⟩) rfl
   have q187 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q188 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨15625, 0, 0⟩) rfl
   have q189 := @RankCircuits.Cash.Proof.epsL ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q189 rfl
   have q191 := @RankCircuits.Cash.Proof.epsL ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q192 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q191 (@Eq.refl Bool true)
   have q193 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 248776, 0⟩)
     (⟨248776, 0, 0⟩) rfl
   have q194 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q195 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q193 q194
   have q196 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q106 q187 q94 q188 q190 q192 q195 (@Eq.refl Bool true)
   have q197 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q112 rfl
   have q198 := @RankCircuits.Cash.Proof.epsR ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q198 (@Eq.refl Bool true)
   have q200 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q201 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q199 q197 q200
   have q202 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q186 q201 (RankCircuits.Cash.L.packD _ _ q196)
   have q203 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q202
   have q204 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl
   have q205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨4, 0, 0⟩) (⟨0, 995104, 17856⟩) q112 rfl
   have q206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q198 rfl
   have q207 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 995104, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q208 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q206 q205 q207
   have q209 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q203 q204 q208
   have q210 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q180 q185) q209 (@RankCircuits.Cash.Proof.both ℝ _ q183 q184 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q183 _)
     (@RankCircuits.Cash.Proof.aj ℝ _ q184 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q212 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   let q213 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q212) 1 RankCircuits.Cash.Proof.eps
   let q214 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q213
   let q215 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q163 q131) q214
   have q216 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q212
   have q217 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q4) q152
   have q218 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q130 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q219 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q159 q218 q85
   let q220 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q213
   have q221 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q219 (@RankCircuits.Cash.Proof.azl ℝ q7 q220)
   have q222 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q217 q126 q216 q72 (@RankCircuits.Cash.Proof.aj ℝ q7 q163 q131) q221
   let q227 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 5 RankCircuits.Cash.Proof.eps)
   let q229 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 4 RankCircuits.Cash.Proof.eps)
   have q230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 2 q19) rfl
   have q232 := fun (q228 : RankCircuits.Cash.L.D q229 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q230 _ _ _ (RankCircuits.Cash.L.refute _ _ q55) (RankCircuits.Cash.L.refute _ _ q55) q228 rfl
   have q234 := fun (q226 : RankCircuits.Cash.L.D q227 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q66 _ _ _ (RankCircuits.Cash.L.refute _ _ q232) (RankCircuits.Cash.L.refute _ _ q53) q226 rfl
   have q236 := fun (q225 : RankCircuits.Cash.L.D q123 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q68 _ _ _ (RankCircuits.Cash.L.refute _ _ q234) (RankCircuits.Cash.L.refute _ _ q234) q225 rfl
   have q238 := fun (q224 : RankCircuits.Cash.L.D q125 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q70 _ _ _ (RankCircuits.Cash.L.refute _ _ q236) (RankCircuits.Cash.L.refute _ _ q236) q224 rfl
   have q240 := fun (q223 : RankCircuits.Cash.L.D q212 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q72 _ _ _ (RankCircuits.Cash.L.refute _ _ q53) (RankCircuits.Cash.L.refute _ _ q238) q223 rfl
   have q241 := @RankCircuits.Cash.L.weaken ℝ _ q212 1 3 rfl (RankCircuits.Cash.L.refute _ _ q240)
   have q243 := fun (q211 : RankCircuits.Cash.L.D q215 3) => RankCircuits.Cash.L.orClash _ _ _ _ q222 q241 (@RankCircuits.Cash.L.negD ℝ _ q215 _ 3 (@RankCircuits.Cash.Proof.both ℝ _ _ q214 _ q220 _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ q163 q131 q156 _ _ _ _ q154 q134 q85) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q213 _ _ (@Eq.refl Bool true)) q85) q211)
   have q244 := @RankCircuits.Cash.L.unpackD ℝ q7 q215 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q243)
   have q245 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q227
   let q246 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q227) 1 RankCircuits.Cash.Proof.eps
   have q247 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q246 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q248 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q246 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q249 := @RankCircuits.Cash.Proof.left1 ℝ _ q139 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q246) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q246) RankCircuits.Cash.Proof.z q139 q248 (@RankCircuits.Cash.Proof.azr ℝ q7 q139)
   have q250 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q245 q124 q68 q247 q249
   have q251 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q250)
   have q252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q127) rfl
   have q253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q246) (@Eq.refl Bool true)
   let q254 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q127
   let q255 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q246
   have q256 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q252 q253 (@RankCircuits.Cash.Proof.aj ℝ q7 q254 q255)
   let q258 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q22) 1 RankCircuits.Cash.Proof.eps
   let q259 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q258
   let q260 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q163 q103) q259
   have q261 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q22
   have q262 := @RankCircuits.Cash.Proof.left0 ℝ _ q156 q11 q163 RankCircuits.Cash.Proof.z q11 q159 (@RankCircuits.Cash.Proof.azl ℝ q7 q11)
   have q263 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q258 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q264 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q258
   have q265 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q156 q11) q264 q163 q259 q11 RankCircuits.Cash.Proof.z q11 q262 q263 (@RankCircuits.Cash.Proof.azr ℝ q7 q11)
   have q266 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q261 q217 q17 q20 (@RankCircuits.Cash.Proof.ajs ℝ q7 q259 q163) q265
   have q267 := @RankCircuits.Cash.L.weaken ℝ _ q9 1 3 rfl (RankCircuits.Cash.L.refute _ _ q65)
   have q269 := fun (q257 : RankCircuits.Cash.L.D q260 3) => RankCircuits.Cash.L.orClash _ _ _ _ q266 q267 (@RankCircuits.Cash.L.negD ℝ _ q260 _ 3 (@RankCircuits.Cash.Proof.both ℝ _ _ q259 _ q264 _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ q163 q103 q156 q11 _ _ _ q154 q91 q85) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q258 _ _ (@Eq.refl Bool true)) q85) q257)
   have q270 := @RankCircuits.Cash.L.unpackD ℝ q7 q260 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q269)
   have q271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q258) rfl
   have q272 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q153) rfl
   have q273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q10) rfl
   have q274 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q272 q273 (@RankCircuits.Cash.Proof.aj ℝ q7 q156 q11)
   have q275 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q156 q11) q264
   have q276 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q274 q271 q275
   have q277 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q251 q256) (RankCircuits.Cash.Proof.heqMul _ _ _ q270 q276) (@RankCircuits.Cash.Proof.right0 ℝ _ _ q264 _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ q254 q255 q156 q11 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q254 q156) (@RankCircuits.Cash.Proof.aj ℝ _ q255 q11) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q264))
   have q278 := @RankCircuits.Cash.Proof.right1 ℝ _ q254 q156 q163 RankCircuits.Cash.Proof.z q254 q154 (@RankCircuits.Cash.Proof.azr ℝ q7 q254)
   let q279 := RankCircuits.Cash.Proof.node q255 q11
   let q280 := RankCircuits.Cash.Proof.node q131 q279
   have q281 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q278 (@RankCircuits.Cash.Proof.aj ℝ q7 q131 q279) (@RankCircuits.Cash.Proof.aj ℝ q7 q254 q280)
   have q282 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q254 q280) (RankCircuits.Cash.Proof.node q264 q214)
   have q283 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q281 (@RankCircuits.Cash.Proof.ajs ℝ q7 q214 q264) q282
   have q284 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ q244 q277 q283
   have q285 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q210 q284 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q254 q280 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q280) (@RankCircuits.Cash.Proof.aj ℝ _ q254 _)) (@RankCircuits.Cash.Proof.both ℝ _ q184 _ q264 q214 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q184 q264) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q214)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q286 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q127 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   let q287 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q153
   have q288 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q286 (@RankCircuits.Cash.Proof.azl ℝ q7 q287)
   have q289 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨675428062414520841723, 0, 178569999999⟩ RankCircuits.Cash.Proof.eps) q287
   have q290 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q288 q289
   have q291 := @RankCircuits.Cash.Proof.right0 ℝ _ q131 q279 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q130) RankCircuits.Cash.Proof.z q279 q218 (@RankCircuits.Cash.Proof.azl ℝ q7 q279)
   let q292 := RankCircuits.Cash.Proof.node q183 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q293 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q291 (@RankCircuits.Cash.Proof.aj ℝ q7 q292 q279)
   have q294 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨675428062414520841723, 0, 178569999999⟩ RankCircuits.Cash.Proof.eps) q287) (RankCircuits.Cash.Proof.node q292 q279)
   have q295 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q290 q293 q294
   have q296 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 97443670285170, 17856⟩)
     (⟨0, 995104, 17856⟩) (⟨0, 97443671280274, 17856⟩) rfl
   let q297 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q150
   have q298 := @RankCircuits.Cash.Proof.aj ℝ q7 q297 (RankCircuits.Cash.Proof.leaf ⟨0, 97443671280274, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q299 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q296 q298
   let q300 := RankCircuits.Cash.Proof.node q297 (RankCircuits.Cash.Proof.leaf ⟨0, 97443671280274, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q301 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q299 (@RankCircuits.Cash.Proof.aj ℝ q7 q214 q300)
   have q302 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q264 q184) (RankCircuits.Cash.Proof.node q214 q300)
   have q303 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q301 q302
   have q304 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q295 q303 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q305 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q170 q285 q304
   have q306 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q176 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q307 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q176 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q308 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q176
   have q309 := @RankCircuits.Cash.Proof.left0 ℝ _ q308 q259 q183 RankCircuits.Cash.Proof.z q259 q307 (@RankCircuits.Cash.Proof.azl ℝ q7 q259)
   have q310 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q172 q261 q23 q306 q309
   have q311 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q258 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q312 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q307 q311 q85
   have q313 := RankCircuits.Cash.L.negD _ _ 4 q312 (RankCircuits.Cash.L.packD _ _ q310)
   have q314 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q176) rfl
   have q315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q258) rfl
   let q316 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q258
   have q317 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q314 q315 (@RankCircuits.Cash.Proof.aj ℝ q7 q177 q316)
   have q318 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q122 q317 q313
   have q319 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q177 q316) RankCircuits.Cash.Proof.Kind.eq q318
   have q320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q176) rfl
   have q321 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q258) rfl
   have q322 := @RankCircuits.Cash.Proof.mulL ℝ _ q177 q316 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q308 q259 (RankCircuits.Cash.Proof.node q308 q259) q320 q321 (@RankCircuits.Cash.Proof.aj ℝ q7 q308 q259)
   let q324 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q31) 1 RankCircuits.Cash.Proof.eps
   let q325 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q34) 1 RankCircuits.Cash.Proof.eps
   let q326 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q325
   let q327 := RankCircuits.Cash.Proof.node q163 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q324) q326)
   have q328 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q34
   have q329 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q31
   have q330 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q325 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q331 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q324
   have q332 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q330 (@RankCircuits.Cash.Proof.azr ℝ q7 q331)
   have q333 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q159 q332 (@RankCircuits.Cash.Proof.azl ℝ q7 q331)
   have q334 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q328 q217 q329 q32 (@RankCircuits.Cash.Proof.ajs ℝ q7 q326 q163) q333
   have q335 := @RankCircuits.Cash.L.weaken ℝ _ q31 1 3 rfl (RankCircuits.Cash.L.refute _ _ q57)
   have q336 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q324 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q337 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q325 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q338 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q324) q326 q331 (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q325) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q336 q337 q85
   have q339 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q154 q338 q85
   have q341 := fun (q323 : RankCircuits.Cash.L.D q327 3) => RankCircuits.Cash.L.orClash _ _ _ _ q334 q335 (RankCircuits.Cash.L.negD _ _ _ q339 q323)
   have q342 := @RankCircuits.Cash.L.unpackD ℝ q7 q327 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q341)
   have q343 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q153) rfl
   have q344 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q324) rfl
   have q345 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q325) (@Eq.refl Bool true)
   let q346 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q324
   let q347 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q325
   have q348 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q344 q345 (@RankCircuits.Cash.Proof.aj ℝ q7 q346 q347)
   let q349 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q153
   have q350 := @RankCircuits.Cash.Proof.aj ℝ q7 q349 (RankCircuits.Cash.Proof.node q346 q347)
   have q351 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q343 q348 q350
   have q352 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q324 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q353 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q324 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q354 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q173)
   have q355 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q353 q354
   have q356 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q329 q171 q29 q352 q355
   have q357 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q173 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q358 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q324) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q173) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q324) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q173) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q353 q357 q85
   have q359 := RankCircuits.Cash.L.negD _ _ 4 q358 (RankCircuits.Cash.L.packD _ _ q356)
   have q360 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q324) rfl
   have q361 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q173) rfl
   let q362 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q173
   have q363 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q360 q361 (@RankCircuits.Cash.Proof.aj ℝ q7 q331 q362)
   have q364 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q122 q363 q359
   have q365 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q331 q362) RankCircuits.Cash.Proof.Kind.eq q364
   have q366 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q324) rfl
   have q367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q173) rfl
   let q368 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q173
   have q369 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q324) q368
   have q370 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q366 q367 q369
   have q371 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q324 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q372 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q324) q368 q346 RankCircuits.Cash.Proof.z q368 q371 (@RankCircuits.Cash.Proof.azl ℝ q7 q368)
   have q373 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q372 (@RankCircuits.Cash.Proof.aj ℝ q7 q368 q347)
   have q374 := @RankCircuits.Cash.Proof.aj ℝ q7 q349 (RankCircuits.Cash.Proof.node q368 q347)
   have q375 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q373 q374
   have q376 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q342 q351) (RankCircuits.Cash.Proof.heqMul _ _ _ q365 q370) q375
   have q377 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q319 q322) q376 (@RankCircuits.Cash.Proof.both ℝ _ q308 q259 q349 _ _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q308 q349) (@RankCircuits.Cash.Proof.right0 ℝ _ q368 q347 q259 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q259 q368) (@RankCircuits.Cash.Proof.aj ℝ _ _ q347)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q379 := RankCircuits.Cash.Proof.node q220 q15
   let q380 := RankCircuits.Cash.Proof.node q379 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q381 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q220
   have q382 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q213 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q383 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q382 (@RankCircuits.Cash.Proof.azl ℝ q7 q92)
   have q384 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q214 q92) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q220 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q92 RankCircuits.Cash.Proof.z q92 q383 q107 (@RankCircuits.Cash.Proof.azr ℝ q7 q92)
   have q385 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q106 q216 q16 q74 q381 q384
   have q386 := RankCircuits.Cash.L.posScaleD _ _ _ _ q94 q95 q241
   have q387 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q213 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q388 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q387 q98 q85
   have q389 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q390 := @RankCircuits.Cash.Proof.both ℝ _ q379 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q214 q92) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q388 q389 q85
   have q392 := fun (q378 : RankCircuits.Cash.L.D q380 3) => RankCircuits.Cash.L.orClash _ _ _ _ q385 q386 (RankCircuits.Cash.L.negD _ _ _ q390 q378)
   have q393 := @RankCircuits.Cash.L.unpackD ℝ q7 q380 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q392)
   have q394 := @RankCircuits.Cash.L.linkAtom ℝ q7 RankCircuits.Cash.L.Rules.realLaw q229
   have q395 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q325 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q396 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q325 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q397 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q229) 1 RankCircuits.Cash.Proof.eps
   let q398 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q397
   have q399 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q396 (@RankCircuits.Cash.Proof.azl ℝ q7 q398)
   have q400 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q328 q394 q230 q395 q399
   have q401 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q397 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q402 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q396 q401 q85
   have q403 := RankCircuits.Cash.L.negD _ _ 4 q402 (RankCircuits.Cash.L.packD _ _ q400)
   have q404 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q325) rfl
   have q405 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q397) rfl
   let q406 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q397
   have q407 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q404 q405 (@RankCircuits.Cash.Proof.aj ℝ q7 q326 q406)
   have q408 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q122 q407 q403
   have q409 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q326 q406) RankCircuits.Cash.Proof.Kind.eq q408
   have q410 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q325) rfl
   have q411 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q397) rfl
   let q412 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q325
   have q413 := @RankCircuits.Cash.Proof.aj ℝ q7 q412 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q397)
   have q414 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q410 q411 q413
   have q415 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q393 (RankCircuits.Cash.Proof.heqMul _ _ _ q409 q414) (@RankCircuits.Cash.Proof.both ℝ _ q379 _ q412 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q379 q412)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q417 := @RankCircuits.Cash.L.linkOne ℝ q7 RankCircuits.Cash.L.Rules.realLaw
   have q418 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨8, 0, 0⟩) rfl
   have q419 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q19 rfl
   have q420 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
     (⟨6, 0, 0⟩) rfl
   have q421 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q19 rfl
   have q422 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨3, 0, 0⟩) rfl
   have q423 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q19 rfl
   have q424 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨2, 0, 0⟩) rfl
   have q425 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q106 q106 q94 q94 q423 q424
   have q426 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q425 q106 q204 q94 q421 q422
   have q427 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q426 q426 q418 q418 q419 q420
   have q428 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨64, 0, 0⟩) rfl
   have q429 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q19 rfl
   have q430 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q427 q187 q428 q188 q429 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q431 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1, 0, 999999⟩) rfl
   have q432 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1000000, 0, 0⟩) rfl
   have q433 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
   have q434 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
   have q435 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q436 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q435 q434 q85
   have q437 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q417 q430 q431 q432 q433 q436
   have q438 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q19 rfl
   have q439 := @RankCircuits.Cash.L.topD ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q440 := RankCircuits.Cash.L.posScaleD _ _ _ _ q431 q438 q439
   have q441 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
   have q442 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q19 rfl
   have q443 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q7 1000000) q442
   have q444 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q7) q443 q438
   have q445 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q7 1 1000000) q444
   have q446 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q445 q45 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q447 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q446 (And.right (ssmall e))
   have q448 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q43) rfl
   have q449 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q433 q448 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q450 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q432 q449 (RankCircuits.Cash.L.packD _ _ q447)
   have q451 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q452 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q43 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
   have q453 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q451 q452 q85
   have q454 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q19 rfl
   have q455 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q43) rfl
   have q456 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q454 q455 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q457 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q431 q456 (RankCircuits.Cash.L.negD _ _ _ q453 q450)
   have q458 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q149
   have q459 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
   have q460 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q43)
   have q461 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q459 q460
   have q462 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q463 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
   have q464 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q463 (@RankCircuits.Cash.Proof.azr ℝ q7 q164)
   have q465 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q462 q464 (@RankCircuits.Cash.Proof.azl ℝ q7 q164)
   have q467 := fun (q416 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q164 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q458 q437 q461 q465 1 _ _ _ (RankCircuits.Cash.L.packD _ _ q49) q440 q457 q416 (@Eq.refl Bool true)
   have q468 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q462 (@RankCircuits.Cash.Proof.both ℝ _ q164 _ q155 _ _ _ _ q151 q463 q85) q85
   have q469 := RankCircuits.Cash.L.negD _ _ _ q468 (RankCircuits.Cash.L.refute _ _ q467)
   have q470 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q155 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) RankCircuits.Cash.Proof.Kind.ge q469
   have q471 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) q198 rfl
   have q472 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q150) rfl
   have q473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨4, 0, 0⟩) (⟨0, 24, 0⟩) q112 rfl
   have q474 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q472 q473 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q475 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q150
   have q476 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q475 (RankCircuits.Cash.Proof.leaf ⟨0, 24, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have q477 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q471 q474 q476
   have q478 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q470 q204 q477
   have q479 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨50000000, 0, 34657358⟩) rfl
   have q480 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q481 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q482 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q480 q481
   have q483 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q106 q482)
   have q484 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q480 q389 q85
   have q485 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q19 rfl
   have q486 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q112 rfl
   have q487 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q485 q486 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q488 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q479 q487 (RankCircuits.Cash.L.negD _ _ 1 q484 q483)
   have q489 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
     (⟨50000000, 0, 34657358⟩) rfl
   have q490 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q451 q489 q85
   have q491 := @RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q490 q488)
   have q492 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨675428062414520841723, 0, 178569999999⟩) (⟨0, 675428062414520841723, 178569999999⟩) q19 rfl
   have q493 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨675428062414520841723, 0, 178569999999⟩) (⟨97443671690985, 0, 17856⟩) q112 rfl
   have q494 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q492 q493 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q495 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q491 q117 q494
   have q496 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 675428062414520841723, 178569999999⟩ RankCircuits.Cash.Proof.eps)
   have q497 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 24, 0⟩)
     (⟨97443671690985, 0, 17856⟩) (⟨97443671262417, 0, 17856⟩) rfl
   have q498 := @RankCircuits.Cash.Proof.aj ℝ q7 q475 (RankCircuits.Cash.Proof.leaf ⟨97443671262417, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q499 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q497 q498
   have q500 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 675428062414520841723, 178569999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩
     (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.node q475 (RankCircuits.Cash.Proof.leaf
     ⟨97443671262417, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have q501 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q496 q499 q500
   have q502 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q478 q495 q501
   let q504 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q163 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q246)) q398
   have q505 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q397 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q506 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q246
   have q507 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q159 (@RankCircuits.Cash.Proof.azl ℝ q7 q506)
   have q508 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q507 q505 (@RankCircuits.Cash.Proof.azr ℝ q7 q506)
   have q509 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q394 q217 q245 q66 (@RankCircuits.Cash.Proof.ajs ℝ q7 q398 q163) q508
   have q510 := @RankCircuits.Cash.L.weaken ℝ _ q227 1 3 rfl (RankCircuits.Cash.L.refute _ _ q234)
   have q511 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q246 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q512 := @RankCircuits.Cash.Proof.both ℝ _ q163 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q246) q156 q506 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q154 q511 q85
   have q513 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q512 q401 q85
   have q515 := fun (q503 : RankCircuits.Cash.L.D q504 3) => RankCircuits.Cash.L.orClash _ _ _ _ q509 q510 (RankCircuits.Cash.L.negD _ _ _ q513 q503)
   have q516 := @RankCircuits.Cash.L.unpackD ℝ q7 q504 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q515)
   have q517 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q397) rfl
   have q518 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q246) rfl
   let q519 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q246
   have q520 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q166 q518 (@RankCircuits.Cash.Proof.aj ℝ q7 q287 q519)
   have q521 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q287 q519) (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q397)
   have q522 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q520 q517 q521
   have q523 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q502 (RankCircuits.Cash.Proof.heqMul _ _ _ q516 q522) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ q287 q519 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q287) (@RankCircuits.Cash.Proof.aj ℝ _ _ q519) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q524 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q397 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q525 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
     (⟨97443671262417, 0, 17856⟩) (⟨97443671280274, 0, 17856⟩) rfl
   have q526 := @RankCircuits.Cash.Proof.aj ℝ q7 q475 (RankCircuits.Cash.Proof.leaf ⟨97443671280274, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q527 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q525 q526
   let q528 := RankCircuits.Cash.Proof.node q475 (RankCircuits.Cash.Proof.leaf ⟨97443671280274, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q529 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q527 q524 (@RankCircuits.Cash.Proof.azr ℝ q7 q528)
   let q530 := RankCircuits.Cash.Proof.node q379 q412
   have q531 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q529 (@RankCircuits.Cash.Proof.aj ℝ q7 q530 q528)
   have q532 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 675428062414520841723, 178569999999⟩ RankCircuits.Cash.Proof.eps) q287)
     (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q519))
     (RankCircuits.Cash.Proof.node q530 q528)
   have q533 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q531 q532
   have q534 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q415 q523 q533
   have q535 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q325 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
   have q536 := @RankCircuits.Cash.Proof.right1 ℝ _ q379 q412 q347 RankCircuits.Cash.Proof.z q379 q535 (@RankCircuits.Cash.Proof.azr ℝ q7 q379)
   let q537 := RankCircuits.Cash.Proof.node q379 q528
   have q538 := @RankCircuits.Cash.Proof.right0 ℝ _ q530 q528 q347 q379 q537 q536 (@RankCircuits.Cash.Proof.aj ℝ q7 q379 q528)
   let q539 := RankCircuits.Cash.Proof.node q259 q368
   have q540 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q538 (@RankCircuits.Cash.Proof.aj ℝ q7 q539 q537)
   have q541 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q153 (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   let q542 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q153
   have q543 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 675428062414520841723, 178569999999⟩ RankCircuits.Cash.Proof.eps) q542
   have q544 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q541 q543
   have q545 := @RankCircuits.Cash.Proof.aj ℝ q7 q308 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   let q546 := RankCircuits.Cash.Proof.node q308 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q547 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q545 (@RankCircuits.Cash.Proof.aj ℝ q7 q546 q519)
   let q548 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 675428062414520841723, 178569999999⟩ RankCircuits.Cash.Proof.eps) q542
   let q549 := RankCircuits.Cash.Proof.node q546 q519
   have q550 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q544 q547 (@RankCircuits.Cash.Proof.aj ℝ q7 q548 q549)
   have q551 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q548 q549) (RankCircuits.Cash.Proof.node q539 q537)
   have q552 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q550 q540 q551
   have q553 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q377 q534 q552
   have q554 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q246 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q555 := @RankCircuits.Cash.Proof.left0 ℝ _ q255 q11 q519 RankCircuits.Cash.Proof.z q11 q554 (@RankCircuits.Cash.Proof.azl ℝ q7 q11)
   have q556 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q176 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q557 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q558 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q556 q557 q85
   have q559 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q558 q555 (@RankCircuits.Cash.Proof.azl ℝ q7 q11)
   have q560 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨675428062414520841723, 0, 178569999999⟩) (⟨0, 675428062414520841723, 178569999999⟩) rfl
   have q561 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q153 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q562 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q560 q561 q85
   have q563 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q562 q559 (@RankCircuits.Cash.Proof.azl ℝ q7 q11)
   have q564 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q173 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q565 := @RankCircuits.Cash.Proof.both ℝ _ q264 q184 q259 q368 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q263 q564 q85
   have q566 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q382 (@RankCircuits.Cash.Proof.azl ℝ q7 q15)
   have q567 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q150 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q568 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 97443671280274, 17856⟩)
     (⟨97443671280274, 0, 17856⟩) rfl
   have q569 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q567 q568 q85
   have q570 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q566 q569 (@RankCircuits.Cash.Proof.azr ℝ q7 q15)
   have q571 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q264 q184) (RankCircuits.Cash.Proof.node q214 q300) q539 q537 RankCircuits.Cash.Proof.z q15 q15 q565 q570 (@RankCircuits.Cash.Proof.azl ℝ q7 q15)
   have q572 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q563 q571 (@RankCircuits.Cash.Proof.aj ℝ q7 q11 q15)
   have q573 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q305 q553 q572
   have q574 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q575 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q91 q574 q85
   have q577 := fun (q1 : ¬q5 ≤ q4 ^ 25) => have q82 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q81 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q87 := (RankCircuits.Cash.L.negD _ _ 1 q86
     (RankCircuits.Cash.L.packD _ _ q82) :); have q101 := (fun (q6 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q11 q15) 5) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q16 q17 q90 q93 _ _ 1 6 q96
     (RankCircuits.Cash.L.refute _ _ q65) (RankCircuits.Cash.L.negD _ _ 2 q89 q87) (RankCircuits.Cash.L.negD _ _ _ q99 q6) (@Eq.refl Bool true) :); have q102 := (RankCircuits.Cash.L.negD _ _ _ q99 (RankCircuits.Cash.L.refute _ _ q101) :);
     have q104 := (@RankCircuits.Cash.L.unpackD ℝ q7 (RankCircuits.Cash.Proof.node q103 q92) RankCircuits.Cash.Proof.Kind.gt q102 :); have q576 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q104 q573 q575 :);
     (RankCircuits.Cash.Proof.hfalse q576 :)
   exact Classical.byContradiction q577)

theorem far_c : e.s⁻¹ ^ 500 ≤ radius (dir T.c) := by
  obtain ⟨i,h⟩ := T.far
  exact (h.trans (le_abs_self _)).trans (abs_le_radius (dir T.c) (some i))

set_option maxHeartbeats 4000000 in
theorem y_threshold : e.s⁻¹ ^ 30 ≤ e.s ^ 60 * radius (dir T.c) := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := e.s
   let q3 := q2⁻¹
   let q4 := radius (dir T.c)
   let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 30 RankCircuits.Cash.Proof.eps)
   let q8 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps
   let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
   let q10 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
   let q11 := RankCircuits.Cash.Proof.pre q2 60 q10
   let q12 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11
   let q13 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q12) 1 RankCircuits.Cash.Proof.eps
   let q14 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13
   let q15 := RankCircuits.Cash.Proof.node q9 q14
   have q16 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q7
   have q17 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q12
   have q19 := RankCircuits.Cash.Proof.preL q2 _ _ _ 60 (@RankCircuits.Cash.Proof.epsL ℝ q6 q10)
   have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
   let q22 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 60 RankCircuits.Cash.Proof.eps)
   have q23 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
   have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 30 30 q23) rfl
   let q26 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 30 RankCircuits.Cash.Proof.eps)
   have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 15 15 q23) rfl
   let q29 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 15 RankCircuits.Cash.Proof.eps)
   have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 14 1 q23) rfl
   let q32 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 14 RankCircuits.Cash.Proof.eps)
   have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 7 7 q23) rfl
   let q35 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 7 RankCircuits.Cash.Proof.eps)
   have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 1 q23) rfl
   let q38 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 6 RankCircuits.Cash.Proof.eps)
   have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q23) rfl
   let q41 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 3 RankCircuits.Cash.Proof.eps)
   have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q23) rfl
   let q44 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps)
   have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q23) rfl
   have q46 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (ssmall e))
   have q48 := fun (q43 : RankCircuits.Cash.L.D q44 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q45 1 1 _ (RankCircuits.Cash.L.packD _ _ q46) (RankCircuits.Cash.L.packD _ _ q46) q43 rfl
   have q50 := fun (q40 : RankCircuits.Cash.L.D q41 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q42 _ 1 _ (RankCircuits.Cash.L.refute _ _ q48) (RankCircuits.Cash.L.packD _ _ q46) q40 rfl
   have q52 := fun (q37 : RankCircuits.Cash.L.D q38 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q39 _ _ _ (RankCircuits.Cash.L.refute _ _ q50) (RankCircuits.Cash.L.refute _ _ q50) q37 rfl
   have q54 := fun (q34 : RankCircuits.Cash.L.D q35 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q36 _ 1 _ (RankCircuits.Cash.L.refute _ _ q52) (RankCircuits.Cash.L.packD _ _ q46) q34 rfl
   have q56 := fun (q31 : RankCircuits.Cash.L.D q32 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q33 _ _ _ (RankCircuits.Cash.L.refute _ _ q54) (RankCircuits.Cash.L.refute _ _ q54) q31 rfl
   have q58 := fun (q28 : RankCircuits.Cash.L.D q29 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q30 _ 1 _ (RankCircuits.Cash.L.refute _ _ q56) (RankCircuits.Cash.L.packD _ _ q46) q28 rfl
   have q60 := fun (q25 : RankCircuits.Cash.L.D q26 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q27 _ _ _ (RankCircuits.Cash.L.refute _ _ q58) (RankCircuits.Cash.L.refute _ _ q58) q25 rfl
   have q62 := fun (q21 : RankCircuits.Cash.L.D q22 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q24 _ _ _ (RankCircuits.Cash.L.refute _ _ q60) (RankCircuits.Cash.L.refute _ _ q60) q21 rfl
   let q64 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   have q65 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q64
   let q67 := RankCircuits.Cash.Proof.pre q3 500 RankCircuits.Cash.Proof.eps
   let q68 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q67
   have q69 := RankCircuits.Cash.Proof.preB q3 _ _ _ 250 250 q23
   have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
   let q72 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 250 RankCircuits.Cash.Proof.eps)
   have q73 := RankCircuits.Cash.Proof.preB q3 _ _ _ 125 125 q23
   have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
   let q76 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 125 RankCircuits.Cash.Proof.eps)
   have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 124 1 q23) rfl
   let q79 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 124 RankCircuits.Cash.Proof.eps)
   have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 62 62 q23) rfl
   let q82 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 62 RankCircuits.Cash.Proof.eps)
   have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 31 31 q23) rfl
   let q85 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 31 RankCircuits.Cash.Proof.eps)
   have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 30 1 q23) rfl
   have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 15 15 q23) rfl
   let q90 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 15 RankCircuits.Cash.Proof.eps)
   have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 14 1 q23) rfl
   let q93 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 14 RankCircuits.Cash.Proof.eps)
   have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 7 7 q23) rfl
   let q96 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 7 RankCircuits.Cash.Proof.eps)
   have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 1 q23) rfl
   let q99 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 6 RankCircuits.Cash.Proof.eps)
   have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 3 q23) rfl
   let q102 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 3 RankCircuits.Cash.Proof.eps)
   have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q23) rfl
   let q105 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps)
   have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q23) rfl
   have q108 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q6 q2)
   let q114 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q116 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q115
   have q117 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q114)
   have q118 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q116 q117
   have q121 := fun (q113 : q2 ≤ 0) => have q119 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q118 q113 :); have q120 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q119)
     (@RankCircuits.Cash.L.negD ℝ _ _ _ 1 q115 (RankCircuits.Cash.L.packD _ _ q46)) :); (RankCircuits.Cash.L.botD _ q120 :)
   have q122 := fun (q107 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps)) 6) => have q112 := (fun (q109 : 0 < q2⁻¹) =>
     have q110 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q2 q2 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)
     (@RankCircuits.Cash.Proof.normAtom ℝ _ q2) (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _))
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) q109 :); have q111 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q110) q107 :); (RankCircuits.Cash.L.botD _ q111 :) :); (Or.elim (And.left (And.right q108)) q112 q121 :)
   have q124 := fun (q104 : RankCircuits.Cash.L.D q105 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q106 _ _ _ (RankCircuits.Cash.L.refute _ _ q122) (RankCircuits.Cash.L.refute _ _ q122) q104 rfl
   have q126 := fun (q101 : RankCircuits.Cash.L.D q102 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q103 _ _ _ (RankCircuits.Cash.L.refute _ _ q124) (RankCircuits.Cash.L.refute _ _ q122) q101 rfl
   have q128 := fun (q98 : RankCircuits.Cash.L.D q99 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q100 _ _ _ (RankCircuits.Cash.L.refute _ _ q126) (RankCircuits.Cash.L.refute _ _ q126) q98 rfl
   have q130 := fun (q95 : RankCircuits.Cash.L.D q96 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q97 _ _ _ (RankCircuits.Cash.L.refute _ _ q128) (RankCircuits.Cash.L.refute _ _ q122) q95 rfl
   have q132 := fun (q92 : RankCircuits.Cash.L.D q93 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q94 _ _ _ (RankCircuits.Cash.L.refute _ _ q130) (RankCircuits.Cash.L.refute _ _ q130) q92 rfl
   have q134 := fun (q89 : RankCircuits.Cash.L.D q90 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q91 _ _ _ (RankCircuits.Cash.L.refute _ _ q132) (RankCircuits.Cash.L.refute _ _ q122) q89 rfl
   have q136 := fun (q87 : RankCircuits.Cash.L.D q7 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q88 _ _ _ (RankCircuits.Cash.L.refute _ _ q134) (RankCircuits.Cash.L.refute _ _ q134) q87 rfl
   have q138 := fun (q84 : RankCircuits.Cash.L.D q85 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q86 _ _ _ (RankCircuits.Cash.L.refute _ _ q136) (RankCircuits.Cash.L.refute _ _ q122) q84 rfl
   have q140 := fun (q81 : RankCircuits.Cash.L.D q82 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q83 _ _ _ (RankCircuits.Cash.L.refute _ _ q138) (RankCircuits.Cash.L.refute _ _ q138) q81 rfl
   have q142 := fun (q78 : RankCircuits.Cash.L.D q79 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q80 _ _ _ (RankCircuits.Cash.L.refute _ _ q140) (RankCircuits.Cash.L.refute _ _ q140) q78 rfl
   have q144 := fun (q75 : RankCircuits.Cash.L.D q76 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q77 _ _ _ (RankCircuits.Cash.L.refute _ _ q142) (RankCircuits.Cash.L.refute _ _ q122) q75 rfl
   have q146 := fun (q71 : RankCircuits.Cash.L.D q72 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q74 _ _ _ (RankCircuits.Cash.L.refute _ _ q144) (RankCircuits.Cash.L.refute _ _ q144) q71 rfl
   have q148 := fun (q66 : RankCircuits.Cash.L.D q68 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q70 _ _ _ (RankCircuits.Cash.L.refute _ _ q146) (RankCircuits.Cash.L.refute _ _ q146) q66 rfl
   have q149 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 1 _ q105 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q106)
     (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q103
   have q150 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q149 q100
   have q151 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q150 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q97
   have q152 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q151 q94
   have q153 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q152 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q91
   have q154 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q153 q88
   have q155 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q154 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q86
   have q156 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q155 q83
   have q157 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q156 q80
   have q158 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q157 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q77
   have q159 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q158 q74
   have q160 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q159 q70
   have q161 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q162 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q160 q161) (@RankCircuits.Cash.Proof.ajs ℝ _ q64 _)
   have q163 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q162 (@far_c e Z T)
   have q164 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q165 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q166 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
   have q167 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q164 q165 q166
   have q168 := RankCircuits.Cash.L.negD _ _ 5 q167 (RankCircuits.Cash.L.packD _ _ q163)
   have q169 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q68
   have q170 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q171 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q170 (@RankCircuits.Cash.Proof.azr ℝ q6 q68)
   let q172 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q64) 1 RankCircuits.Cash.Proof.eps
   have q173 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q172 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q174 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q68) 1 RankCircuits.Cash.Proof.eps
   let q175 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q174
   have q176 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q173 (@RankCircuits.Cash.Proof.azr ℝ q6 q175)
   let q177 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q172
   let q178 := RankCircuits.Cash.Proof.node q175 q177
   have q180 := fun (q63 : RankCircuits.Cash.L.D q64 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q169 q65 q171 q176 _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q148) q63 q168 (@RankCircuits.Cash.L.topD ℝ q6 q178)
     (@Eq.refl Bool true)
   have q182 := fun (q18 : RankCircuits.Cash.L.D q12 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _ (RankCircuits.Cash.L.refute _ _ q62) (RankCircuits.Cash.L.refute _ _ q180) q18 rfl
   have q183 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q2 2 q44 _ q41 (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 1 _ q44 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _
     (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2)) q45) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q42) q39
   have q184 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q183 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q36
   have q185 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q184 q33
   have q186 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q185 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q30
   have q187 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q186 q27
   have q188 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q187 q24
   have q189 := @RankCircuits.Cash.Proof.normMul ℝ _ (q2 ^ 60) q4 q22 q64 q12 q188 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q20
   have q190 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q191 := @RankCircuits.Cash.Proof.normNeg ℝ _ (q2 ^ 60 * q4) q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11) q189 q190
   have q192 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q154 q191 (@RankCircuits.Cash.Proof.aj ℝ _ q7 _)
   have q197 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
   have q198 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q199 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q200 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
   have q201 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q199 q200
   have q202 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q198 q201)
   have q203 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q23 rfl
   have q204 := @RankCircuits.Cash.Proof.epsR ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q204 rfl
   have q206 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q203 q205 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q207 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q197 q206 q202
   have q208 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q207
   have q209 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨17527692494845531927599, 0, 44642499999⟩) rfl
   have q210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17527692494845531927599, 0, 44642499999⟩) (⟨17527692494845531927599, 0, 44642499999⟩) q23 rfl
   have q211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨17527692494845531927599, 0, 44642499999⟩) (⟨0, 10114845878460840, 17856⟩) q204 rfl
   have q212 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q210 q211 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q213 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q208 q209 q212
   have q214 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q26
   have q215 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q22
   let q216 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q26) 1 RankCircuits.Cash.Proof.eps
   have q217 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q216 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q218 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q216 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q219 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q22) 1 RankCircuits.Cash.Proof.eps
   let q220 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q219
   have q221 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q218 (@RankCircuits.Cash.Proof.azr ℝ q6 q220)
   have q222 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q214 q215 q24 q217 q221
   have q223 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q222)
   have q224 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q82
   have q225 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q79
   let q226 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q82) 1 RankCircuits.Cash.Proof.eps
   have q227 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q226 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q228 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q226 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q229 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q79) 1 RankCircuits.Cash.Proof.eps
   let q230 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q229
   have q231 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q228 (@RankCircuits.Cash.Proof.azr ℝ q6 q230)
   have q232 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q224 q225 q80 q227 q231
   have q233 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q232)
   have q234 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q229) (@Eq.refl Bool true)
   have q235 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q226) (@Eq.refl Bool true)
   let q236 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q229
   let q237 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q226
   have q238 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q234 q235 (@RankCircuits.Cash.Proof.aj ℝ q6 q236 q237)
   have q239 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q223 (RankCircuits.Cash.Proof.heqMul _ _ _ q233 q238) (@RankCircuits.Cash.Proof.both ℝ _ q220 _ q236 q237 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q220 q236)
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ q237) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q241 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q96) 1 RankCircuits.Cash.Proof.eps
   let q242 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q241
   let q243 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q99) 1 RankCircuits.Cash.Proof.eps
   let q244 := RankCircuits.Cash.Proof.pre (Real.log q3) 1 RankCircuits.Cash.Proof.eps
   let q245 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q244
   let q246 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q242 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q243)) q245
   have q247 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q99
   have q248 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q96
   have q249 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Real.log q3)
   have q250 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q249
   let q251 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q243
   let q252 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q244
   have q253 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q244 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q254 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q243 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q255 := @RankCircuits.Cash.Proof.left1 ℝ _ q242 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q243) q251 RankCircuits.Cash.Proof.z q242 q254 (@RankCircuits.Cash.Proof.azr ℝ q6 q242)
   have q256 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q255 q253 (@RankCircuits.Cash.Proof.azr ℝ q6 q242)
   have q257 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q247 q250 q248 q97 (@RankCircuits.Cash.Proof.aj ℝ q6 q251 q252) q256
   have q258 := @RankCircuits.Cash.L.weaken ℝ _ q96 1 3 rfl (RankCircuits.Cash.L.refute _ _ q130)
   have q260 := fun (q240 : RankCircuits.Cash.L.D q246 3) => RankCircuits.Cash.L.orClash _ _ _ _ q257 q258 q240
   have q261 := @RankCircuits.Cash.L.unpackD ℝ q6 q246 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q260)
   have q262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨60, 0, 0⟩) (⟨0, 60, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q244) rfl
   have q263 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨60, 0, 0⟩) (⟨60, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q241) (@Eq.refl Bool true)
   have q264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨60, 0, 0⟩) (⟨0, 60, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q243) (@Eq.refl Bool true)
   let q265 := RankCircuits.Cash.Proof.leaf ⟨60, 0, 0⟩ q241
   let q266 := RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ q243
   have q267 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q263 q264 (@RankCircuits.Cash.Proof.aj ℝ q6 q265 q266)
   let q268 := RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ q244
   have q269 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q265 q266) q268
   have q270 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q267 q262 q269
   have q271 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q102
   let q272 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q102) 1 RankCircuits.Cash.Proof.eps
   have q273 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q272 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q274 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q272 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q275 := @RankCircuits.Cash.Proof.left1 ℝ _ q251 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q272) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q272) RankCircuits.Cash.Proof.z q251 q274 (@RankCircuits.Cash.Proof.azr ℝ q6 q251)
   have q276 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q271 q247 q100 q273 q275
   have q277 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q276)
   have q278 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨60, 0, 0⟩) (⟨60, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q243) rfl
   have q279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨60, 0, 0⟩) (⟨0, 120, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q272) (@Eq.refl Bool true)
   let q280 := RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ q272
   have q281 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨60, 0, 0⟩ q243) q280
   have q282 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q278 q279 q281
   have q283 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q243 (⟨0, 60, 0⟩) (⟨60, 0, 0⟩) rfl
   have q284 := @RankCircuits.Cash.Proof.left1 ℝ _ q265 q266 (RankCircuits.Cash.Proof.leaf ⟨60, 0, 0⟩ q243) RankCircuits.Cash.Proof.z q265 q283 (@RankCircuits.Cash.Proof.azr ℝ q6 q265)
   have q285 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q284 (@RankCircuits.Cash.Proof.aj ℝ q6 q265 q280)
   have q286 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q265 q280) q268
   have q287 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q285 q286
   have q288 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q261 q270) (RankCircuits.Cash.Proof.heqMul _ _ _ q277 q282) q287
   let q289 := RankCircuits.Cash.Proof.node q220 q236
   let q290 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q216
   let q291 := RankCircuits.Cash.Proof.node q280 q290
   have q292 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q290 q280) (@RankCircuits.Cash.Proof.aj ℝ q6 q237 q291)
   let q293 := RankCircuits.Cash.Proof.node q289 q265
   let q294 := RankCircuits.Cash.Proof.node q237 q291
   have q295 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q289 q265) q292 (@RankCircuits.Cash.Proof.aj ℝ q6 q293 q294)
   have q296 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q293 q294) q268
   have q297 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q295 q296
   have q298 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q239 q288 q297
   have q299 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q213 q298 (@RankCircuits.Cash.Proof.right0 ℝ _ _ q268 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ q293 q294 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q293) (@RankCircuits.Cash.Proof.aj ℝ _ _ q294) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q268))
   have q300 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q72
   let q301 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q72) 1 RankCircuits.Cash.Proof.eps
   have q302 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q301 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q303 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q301 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q304 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q301
   let q305 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q301
   have q306 := @RankCircuits.Cash.Proof.left1 ℝ _ q175 q304 q305 RankCircuits.Cash.Proof.z q175 q303 (@RankCircuits.Cash.Proof.azr ℝ q6 q175)
   have q307 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q300 q169 q70 q302 q306
   have q308 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q307)
   have q309 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q41
   have q310 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q38
   let q311 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q41) 1 RankCircuits.Cash.Proof.eps
   have q312 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q311 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q313 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q311 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q314 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q38) 1 RankCircuits.Cash.Proof.eps
   let q315 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q314
   have q316 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q313 (@RankCircuits.Cash.Proof.azr ℝ q6 q315)
   have q317 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q309 q310 q39 q312 q316
   have q318 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q317)
   have q319 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q314) (@Eq.refl Bool true)
   have q320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q311) (@Eq.refl Bool true)
   let q321 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q314
   let q322 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q311
   have q323 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q319 q320 (@RankCircuits.Cash.Proof.aj ℝ q6 q321 q322)
   have q324 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q308 (RankCircuits.Cash.Proof.heqMul _ _ _ q318 q323) (@RankCircuits.Cash.Proof.both ℝ _ q175 q304 q321 q322 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q175 q321)
     (@RankCircuits.Cash.Proof.ajs ℝ _ q304 q322) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q326 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q76) 1 RankCircuits.Cash.Proof.eps
   let q327 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q230 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q326)) q252
   have q328 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q76
   have q329 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q229 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q330 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q326
   have q331 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q329 (@RankCircuits.Cash.Proof.azl ℝ q6 q330)
   have q332 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q331 q253 (@RankCircuits.Cash.Proof.azr ℝ q6 q330)
   have q333 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q225 q250 q328 q77 (@RankCircuits.Cash.Proof.aj ℝ q6 q230 q252) q332
   have q334 := @RankCircuits.Cash.L.weaken ℝ _ q76 1 3 rfl (RankCircuits.Cash.L.refute _ _ q144)
   have q335 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q244 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q336 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q229 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q337 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q326 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q338 := @RankCircuits.Cash.Proof.both ℝ _ q230 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q326) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q229) q330 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q336 q337 q166
   have q339 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q338 q335 q166
   have q341 := fun (q325 : RankCircuits.Cash.L.D q327 3) => RankCircuits.Cash.L.orClash _ _ _ _ q333 q334 (RankCircuits.Cash.L.negD _ _ _ q339 q325)
   have q342 := @RankCircuits.Cash.L.unpackD ℝ q6 q327 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q341)
   have q343 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q244) rfl
   have q344 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q229) rfl
   have q345 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q326) rfl
   let q346 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q229
   let q347 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q326
   have q348 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q344 q345 (@RankCircuits.Cash.Proof.aj ℝ q6 q346 q347)
   have q349 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q346 q347) (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q244)
   have q350 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q348 q343 q349
   let q352 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q85) 1 RankCircuits.Cash.Proof.eps
   let q353 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q352
   let q354 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8
   let q355 := RankCircuits.Cash.Proof.node q353 (RankCircuits.Cash.Proof.node q354 q245)
   have q356 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q85
   have q357 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q358 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q357 q253 q166
   have q359 := @RankCircuits.Cash.Proof.left1 ℝ _ q353 (RankCircuits.Cash.Proof.node q354 q245) (RankCircuits.Cash.Proof.node q9 q252) RankCircuits.Cash.Proof.z q353 q358 (@RankCircuits.Cash.Proof.azr ℝ q6 q353)
   have q360 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q16 q250 q356 q86 (@RankCircuits.Cash.Proof.aj ℝ q6 q9 q252) q359
   have q361 := @RankCircuits.Cash.L.weaken ℝ _ q85 1 3 rfl (RankCircuits.Cash.L.refute _ _ q138)
   have q363 := fun (q351 : RankCircuits.Cash.L.D q355 3) => RankCircuits.Cash.L.orClash _ _ _ _ q360 q361 q351
   have q364 := @RankCircuits.Cash.L.unpackD ℝ q6 q355 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q363)
   have q365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q352) (@Eq.refl Bool true)
   have q366 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q8) rfl
   have q367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q244) rfl
   have q368 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q366 q367 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q369 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q352
   let q370 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q8
   have q371 := @RankCircuits.Cash.Proof.aj ℝ q6 q369 (RankCircuits.Cash.Proof.node q370 (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q244))
   have q372 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q365 q368 q371
   let q373 := RankCircuits.Cash.Proof.node q347 q369
   have q374 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q347 q369) (@RankCircuits.Cash.Proof.aj ℝ q6 q346 q373)
   have q375 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q244 (⟨0, 4, 0⟩) (⟨0, 16, 0⟩) (⟨0, 20, 0⟩) rfl
   let q376 := RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ q244
   have q377 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q375 (@RankCircuits.Cash.Proof.aj ℝ q6 q370 q376)
   let q378 := RankCircuits.Cash.Proof.node q370 q376
   have q379 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q346 q373) q378
   have q380 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q374 q377 q379
   have q381 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q342 q350) (RankCircuits.Cash.Proof.heqMul _ _ _ q364 q372) q380
   have q382 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
   have q383 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q384 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q385 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q383 q384
   have q386 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q198 q385)
   have q387 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q388 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q383 q387 q166
   have q389 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q23 rfl
   have q390 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q204 rfl
   have q391 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q389 q390 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q392 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q382 q391 (RankCircuits.Cash.L.negD _ _ 1 q388 q386)
   have q393 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q394 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
     (⟨50000000, 0, 34657358⟩) rfl
   have q395 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q393 q394 q166
   have q396 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q395 q392)
   have q397 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨17527692494845531927599, 0, 44642499999⟩) (⟨0, 17527692494845531927599, 44642499999⟩) q23 rfl
   have q398 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨17527692494845531927599, 0, 44642499999⟩) (⟨10114846024387220, 0, 17856⟩) q204 rfl
   have q399 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q397 q398 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q400 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q396 q209 q399
   have q401 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl
   have q402 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q93
   have q403 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q241 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q404 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q241 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q405 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q93) 1 RankCircuits.Cash.Proof.eps
   let q406 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q405
   have q407 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q404 (@RankCircuits.Cash.Proof.azl ℝ q6 q406)
   have q408 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q248 q402 q94 q403 q407
   have q409 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q405 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q410 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q404 q409 q166
   have q411 := RankCircuits.Cash.L.negD _ _ 4 q410 (RankCircuits.Cash.L.packD _ _ q408)
   have q412 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q241) rfl
   have q413 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q405) rfl
   let q414 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q405
   have q415 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q412 q413 (@RankCircuits.Cash.Proof.aj ℝ q6 q242 q414)
   have q416 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q401 q415 q411
   have q417 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q242 q414) RankCircuits.Cash.Proof.Kind.eq q416
   have q418 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 60, 0⟩) (⟨0, 60, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q241) rfl
   have q419 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 60, 0⟩) (⟨30, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q405) rfl
   let q420 := RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ q241
   let q421 := RankCircuits.Cash.Proof.leaf ⟨30, 0, 0⟩ q405
   have q422 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q418 q419 (@RankCircuits.Cash.Proof.aj ℝ q6 q420 q421)
   have q423 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q400 (RankCircuits.Cash.Proof.heqMul _ _ _ q417 q422) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q420 q421 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q420)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q421) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q424 := RankCircuits.Cash.Proof.node q346 q420
   have q425 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 17527692494845531927599, 44642499999⟩ RankCircuits.Cash.Proof.eps) q424
   have q426 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q346 q420) q425
   let q427 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨10114846024387220, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q421
   let q428 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 17527692494845531927599, 44642499999⟩ RankCircuits.Cash.Proof.eps) q424
   let q429 := RankCircuits.Cash.Proof.node q373 q427
   have q430 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q426 (@RankCircuits.Cash.Proof.aj ℝ q6 q373 q427) (@RankCircuits.Cash.Proof.aj ℝ q6 q428 q429)
   have q431 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q428 q429) q378
   have q432 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q430 q431
   have q433 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q381 q423 q432
   have q434 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q324 q433 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q378 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q428 q429 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q429) (@RankCircuits.Cash.Proof.aj ℝ _ q428 _)) (@RankCircuits.Cash.Proof.both ℝ _ q322 q304 q370 q376 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q322 q370) (@RankCircuits.Cash.Proof.ajs ℝ _ q304 q376)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q435 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q352 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q436 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q352 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q437 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q226)
   have q438 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q436 q437
   have q439 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q356 q224 q83 q435 q438
   have q440 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q226 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q441 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q352) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q226) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q352) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q226) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q436 q440 q166
   have q442 := RankCircuits.Cash.L.negD _ _ 4 q441 (RankCircuits.Cash.L.packD _ _ q439)
   have q443 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q352) rfl
   have q444 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q226) rfl
   let q445 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q226
   have q446 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q443 q444 (@RankCircuits.Cash.Proof.aj ℝ q6 q353 q445)
   have q447 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q401 q446 q442
   have q448 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q353 q445) RankCircuits.Cash.Proof.Kind.eq q447
   have q449 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q352) rfl
   have q450 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q226) rfl
   let q451 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q226
   have q452 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q352) q451
   have q453 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q449 q450 q452
   have q456 := fun (q454 : RankCircuits.Cash.L.D q178 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q169 q65 q171 q176 _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q148) (@RankCircuits.Cash.L.topD ℝ q6 q64) q168 q454 rfl
   have q457 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q174 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q458 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q457 q173 q166
   have q459 := RankCircuits.Cash.L.negD _ _ _ q458 (RankCircuits.Cash.L.refute _ _ q456)
   let q460 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q172
   have q461 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q174) q460) RankCircuits.Cash.Proof.Kind.ge q459
   have q462 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q448 q453) q461 (@RankCircuits.Cash.Proof.both ℝ _ _ q451 _ q460 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     (@RankCircuits.Cash.Proof.aj ℝ _ q451 q460) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q464 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q272
   let q465 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q105) 1 RankCircuits.Cash.Proof.eps
   let q466 := RankCircuits.Cash.Proof.node q464 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q465) q245)
   have q467 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q105
   let q468 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q465
   have q469 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q465 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q470 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q465) q245 q468 q252 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q469 q253 q166
   have q471 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q470 (@RankCircuits.Cash.Proof.azr ℝ q6 q464)
   have q472 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q467 q250 q271 q103 (@RankCircuits.Cash.Proof.aj ℝ q6 q468 q252) q471
   have q473 := @RankCircuits.Cash.L.weaken ℝ _ q102 1 3 rfl (RankCircuits.Cash.L.refute _ _ q126)
   have q475 := fun (q463 : RankCircuits.Cash.L.D q466 3) => RankCircuits.Cash.L.orClash _ _ _ _ q472 q473 q463
   have q476 := @RankCircuits.Cash.L.unpackD ℝ q6 q466 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q475)
   have q477 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨120, 0, 0⟩) (⟨120, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q272) rfl
   have q478 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨120, 0, 0⟩) (⟨0, 120, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q465) (@Eq.refl Bool true)
   have q479 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨120, 0, 0⟩) (⟨0, 120, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q244) rfl
   let q480 := RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ q465
   let q481 := RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ q244
   have q482 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q478 q479 (@RankCircuits.Cash.Proof.aj ℝ q6 q480 q481)
   let q483 := RankCircuits.Cash.Proof.leaf ⟨120, 0, 0⟩ q272
   have q484 := @RankCircuits.Cash.Proof.aj ℝ q6 q483 (RankCircuits.Cash.Proof.node q480 q481)
   have q485 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q477 q482 q484
   have q486 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q29
   let q487 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q29) 1 RankCircuits.Cash.Proof.eps
   have q488 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q487 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q489 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q487 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q490 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q216)
   have q491 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q489 q490
   have q492 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q486 q214 q27 q488 q491
   have q493 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q492)
   have q494 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q216) (@Eq.refl Bool true)
   have q495 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q487) (@Eq.refl Bool true)
   let q496 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q216
   let q497 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q487
   have q498 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q494 q495 (@RankCircuits.Cash.Proof.aj ℝ q6 q496 q497)
   have q499 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q476 q485) (RankCircuits.Cash.Proof.heqMul _ _ _ q493 q498) (@RankCircuits.Cash.Proof.both ℝ _ q483 _ q496 q497 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q483 q496) (@RankCircuits.Cash.Proof.left1 ℝ _ q480 q481 q497 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q481 q497) (@RankCircuits.Cash.Proof.aj ℝ _ q480 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q500 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q35
   have q501 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q32
   let q502 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q35) 1 RankCircuits.Cash.Proof.eps
   have q503 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q502 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q504 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q502 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q505 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q32) 1 RankCircuits.Cash.Proof.eps
   let q506 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q505
   have q507 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q504 (@RankCircuits.Cash.Proof.azr ℝ q6 q506)
   have q508 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q500 q501 q33 q503 q507
   have q509 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q508)
   have q510 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q505) (@Eq.refl Bool true)
   have q511 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q502) (@Eq.refl Bool true)
   let q512 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q505
   let q513 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q502
   have q514 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q510 q511 (@RankCircuits.Cash.Proof.aj ℝ q6 q512 q513)
   have q515 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q499 (RankCircuits.Cash.Proof.heqMul _ _ _ q509 q514) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q512 q513 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q512)
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ q513) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q516 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q462 q515 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q517 := @RankCircuits.Cash.Proof.left0 ℝ _ q175 q321 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q174) RankCircuits.Cash.Proof.z q321 q457 (@RankCircuits.Cash.Proof.azl ℝ q6 q321)
   have q518 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q352 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   have q519 := @RankCircuits.Cash.Proof.left1 ℝ _ q347 q369 (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q352) RankCircuits.Cash.Proof.z q347 q518 (@RankCircuits.Cash.Proof.azr ℝ q6 q347)
   have q520 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q519 (@RankCircuits.Cash.Proof.aj ℝ q6 q347 q427)
   let q521 := RankCircuits.Cash.Proof.node q347 q427
   have q522 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q517 q520 (@RankCircuits.Cash.Proof.aj ℝ q6 q321 q521)
   let q523 := RankCircuits.Cash.Proof.node q321 q521
   let q524 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q451 q460) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q483 q496) q512)
   have q525 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q522 (@RankCircuits.Cash.Proof.aj ℝ q6 q523 q524)
   have q526 := @RankCircuits.Cash.Proof.aj ℝ q6 q428 (RankCircuits.Cash.Proof.node q523 q524)
   have q527 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q525 q526
   let q528 := RankCircuits.Cash.Proof.node q370 q322
   have q529 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q244 (⟨0, 20, 0⟩) (⟨0, 120, 0⟩) (⟨0, 140, 0⟩) rfl
   let q530 := RankCircuits.Cash.Proof.leaf ⟨0, 140, 0⟩ q244
   let q531 := RankCircuits.Cash.Proof.node q304 q497
   have q532 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q529 (@RankCircuits.Cash.Proof.aj ℝ q6 q304 q497) (@RankCircuits.Cash.Proof.aj ℝ q6 q530 q531)
   let q533 := RankCircuits.Cash.Proof.node q530 q531
   have q534 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q532 (@RankCircuits.Cash.Proof.aj ℝ q6 q480 q533)
   let q535 := RankCircuits.Cash.Proof.node q513 q528
   have q536 := @RankCircuits.Cash.Proof.aj ℝ q6 q535 (RankCircuits.Cash.Proof.node q480 q533)
   have q537 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q528 q513) q534 q536
   have q538 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q527 q537 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q539 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q434 q516 q538
   have q540 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨17527692494845531927599, 0, 44642499999⟩) (⟨0, 17527692494845531927599, 44642499999⟩) rfl
   have q541 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q229 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q542 := @RankCircuits.Cash.Proof.left1 ℝ _ q220 q236 q346 RankCircuits.Cash.Proof.z q220 q541 (@RankCircuits.Cash.Proof.azr ℝ q6 q220)
   have q543 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q241 (⟨60, 0, 0⟩) (⟨0, 60, 0⟩) rfl
   have q544 := @RankCircuits.Cash.Proof.both ℝ _ q289 q265 q346 q420 q220 RankCircuits.Cash.Proof.z q220 q542 q543 (@RankCircuits.Cash.Proof.azr ℝ q6 q220)
   have q545 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨17527692494845531927599, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps) q293 (RankCircuits.Cash.Proof.leaf
     ⟨0, 17527692494845531927599, 44642499999⟩ RankCircuits.Cash.Proof.eps) q424 RankCircuits.Cash.Proof.z q220 q220 q540 q544 (@RankCircuits.Cash.Proof.azl ℝ q6 q220)
   have q546 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 10114845878460840, 17856⟩)
     (⟨10114846024387220, 0, 17856⟩) (⟨145926380, 0, 17856⟩) rfl
   have q547 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨145926380, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q421
   have q548 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q546 q547
   let q549 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨145926380, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q421
   have q550 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q548 (@RankCircuits.Cash.Proof.aj ℝ q6 q347 q549)
   have q551 := @RankCircuits.Cash.Proof.aj ℝ q6 q321 (RankCircuits.Cash.Proof.node q347 q549)
   have q552 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q550 q551
   have q553 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q226 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
   have q554 := @RankCircuits.Cash.Proof.right0 ℝ _ q451 q460 q237 RankCircuits.Cash.Proof.z q460 q553 (@RankCircuits.Cash.Proof.azl ℝ q6 q460)
   have q555 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q272 (⟨0, 120, 0⟩) (⟨120, 0, 0⟩) rfl
   have q556 := @RankCircuits.Cash.Proof.both ℝ _ q280 q290 q483 q496 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q555 q218 q166
   have q557 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.node q483 q496) q512 q291 RankCircuits.Cash.Proof.z q512 q556 (@RankCircuits.Cash.Proof.azl ℝ q6 q512)
   have q558 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q554 q557 (@RankCircuits.Cash.Proof.aj ℝ q6 q460 q512)
   have q559 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q552 q558 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q560 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q545 q559 (@RankCircuits.Cash.Proof.aj ℝ _ q220 _)
   have q561 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q244 (⟨0, 60, 0⟩) (⟨0, 140, 0⟩) (⟨0, 200, 0⟩) rfl
   let q562 := RankCircuits.Cash.Proof.leaf ⟨0, 200, 0⟩ q244
   have q563 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q561 (@RankCircuits.Cash.Proof.aj ℝ q6 q562 q531)
   let q564 := RankCircuits.Cash.Proof.node q562 q531
   have q565 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q563 (@RankCircuits.Cash.Proof.aj ℝ q6 q480 q564)
   have q566 := @RankCircuits.Cash.Proof.aj ℝ q6 q535 (RankCircuits.Cash.Proof.node q480 q564)
   have q567 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q565 q566
   have q568 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q560 q567 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q569 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q299 q539 q568
   let q571 := RankCircuits.Cash.Proof.pre (Real.log q2) 1 RankCircuits.Cash.Proof.eps
   let q572 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q571
   let q573 := RankCircuits.Cash.Proof.node q315 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q502) q572)
   have q574 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Real.log q2)
   have q575 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q574
   have q576 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q314 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q577 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q571 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q578 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q502
   have q579 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q577 (@RankCircuits.Cash.Proof.azr ℝ q6 q578)
   have q580 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q576 q579 (@RankCircuits.Cash.Proof.azl ℝ q6 q578)
   have q581 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q310 q575 q500 q36 (@RankCircuits.Cash.Proof.aj ℝ q6 q315 q572) q580
   have q582 := @RankCircuits.Cash.L.weaken ℝ _ q35 1 3 rfl (RankCircuits.Cash.L.refute _ _ q54)
   have q583 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q314 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q584 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q502 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q585 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q571 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q586 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q502) q572 q578 (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q571) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q584 q585 q166
   have q587 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q583 q586 q166
   have q589 := fun (q570 : RankCircuits.Cash.L.D q573 3) => RankCircuits.Cash.L.orClash _ _ _ _ q581 q582 (RankCircuits.Cash.L.negD _ _ _ q587 q570)
   have q590 := @RankCircuits.Cash.L.unpackD ℝ q6 q573 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q589)
   have q591 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q314) rfl
   have q592 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q502) rfl
   have q593 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q571) rfl
   let q594 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q502
   let q595 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q571
   have q596 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q592 q593 (@RankCircuits.Cash.Proof.aj ℝ q6 q594 q595)
   let q597 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q314
   have q598 := @RankCircuits.Cash.Proof.aj ℝ q6 q597 (RankCircuits.Cash.Proof.node q594 q595)
   have q599 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q591 q596 q598
   let q601 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q90) 1 RankCircuits.Cash.Proof.eps
   let q602 := RankCircuits.Cash.Proof.node q406 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q601) q252)
   have q603 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q90
   have q604 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q405 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q605 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q601
   have q606 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q253 (@RankCircuits.Cash.Proof.azr ℝ q6 q605)
   have q607 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q604 q606 (@RankCircuits.Cash.Proof.azl ℝ q6 q605)
   have q608 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q402 q250 q603 q91 (@RankCircuits.Cash.Proof.aj ℝ q6 q406 q252) q607
   have q609 := @RankCircuits.Cash.L.weaken ℝ _ q90 1 3 rfl (RankCircuits.Cash.L.refute _ _ q134)
   have q610 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q601 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q611 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q610 q335 q166
   have q612 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q409 q611 q166
   have q614 := fun (q600 : RankCircuits.Cash.L.D q602 3) => RankCircuits.Cash.L.orClash _ _ _ _ q608 q609 (RankCircuits.Cash.L.negD _ _ _ q612 q600)
   have q615 := @RankCircuits.Cash.L.unpackD ℝ q6 q602 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q614)
   have q616 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 30, 0⟩) (⟨0, 30, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q405) rfl
   have q617 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 30, 0⟩) (⟨30, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q601) rfl
   have q618 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 30, 0⟩) (⟨0, 30, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q244) rfl
   have q619 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q617 q618 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q620 := RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ q405
   let q621 := RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ q244
   have q622 := @RankCircuits.Cash.Proof.aj ℝ q6 q620 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨30, 0, 0⟩ q601) q621)
   have q623 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q616 q619 q622
   have q624 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q590 q599) (RankCircuits.Cash.Proof.heqMul _ _ _ q615 q623) (@RankCircuits.Cash.Proof.both ℝ _ q597 _ q620 _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q597 q620) (@RankCircuits.Cash.Proof.both ℝ _ q594 q595 _ q621 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q594 _) (@RankCircuits.Cash.Proof.ajs ℝ _ q595 q621) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q625 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q601 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q626 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q601 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q627 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q601) q9 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q601) RankCircuits.Cash.Proof.z q9 q626 (@RankCircuits.Cash.Proof.azl ℝ q6 q9)
   have q628 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q603 q16 q88 q625 q627
   have q629 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q630 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q626 q629 q166
   have q631 := RankCircuits.Cash.L.negD _ _ 4 q630 (RankCircuits.Cash.L.packD _ _ q628)
   have q632 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q601) rfl
   have q633 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q8) rfl
   have q634 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q632 q633 (@RankCircuits.Cash.Proof.aj ℝ _ q605 _)
   have q635 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q401 q634 q631
   have q636 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q605 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q8)) RankCircuits.Cash.Proof.Kind.eq q635
   have q637 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 30, 0⟩) (⟨0, 30, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q601) rfl
   have q638 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 30, 0⟩) (⟨15, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q8) rfl
   have q639 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q637 q638 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q640 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q44
   have q641 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q571 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q642 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q571 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q643 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q44) 1 RankCircuits.Cash.Proof.eps
   let q644 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q643
   have q645 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q642 (@RankCircuits.Cash.Proof.azr ℝ q6 q644)
   have q646 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q575 q640 q45 q641 q645
   have q647 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q646)
   have q648 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q643) (@Eq.refl Bool true)
   have q649 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q571) rfl
   have q650 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q643) (RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q571)
   have q651 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q648 q649 q650
   have q652 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q636 q639) (RankCircuits.Cash.Proof.heqMul _ _ _ q647 q651) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q654 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q644 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q311)) q572
   have q655 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q643 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q656 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q311
   have q657 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q655 (@RankCircuits.Cash.Proof.azl ℝ q6 q656)
   have q658 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q657 q577 (@RankCircuits.Cash.Proof.azr ℝ q6 q656)
   have q659 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q640 q575 q309 q42 (@RankCircuits.Cash.Proof.aj ℝ q6 q644 q572) q658
   have q660 := @RankCircuits.Cash.L.weaken ℝ _ q41 1 3 rfl (RankCircuits.Cash.L.refute _ _ q50)
   have q661 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q643 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q662 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q311 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q663 := @RankCircuits.Cash.Proof.both ℝ _ q644 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q311) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q643) q656 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q661 q662 q166
   have q664 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q663 q585 q166
   have q666 := fun (q653 : RankCircuits.Cash.L.D q654 3) => RankCircuits.Cash.L.orClash _ _ _ _ q659 q660 (RankCircuits.Cash.L.negD _ _ _ q664 q653)
   have q667 := @RankCircuits.Cash.L.unpackD ℝ q6 q654 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q666)
   have q668 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q571) rfl
   have q669 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q643) rfl
   have q670 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q311) rfl
   let q671 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q643
   let q672 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q311
   have q673 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q669 q670 (@RankCircuits.Cash.Proof.aj ℝ q6 q671 q672)
   have q674 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q671 q672) (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q571)
   have q675 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q673 q668 q674
   have q676 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q643 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   let q677 := RankCircuits.Cash.Proof.leaf ⟨15, 0, 0⟩ q8
   have q678 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q676 (@RankCircuits.Cash.Proof.azr ℝ q6 q677)
   have q679 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q678 (@RankCircuits.Cash.Proof.aj ℝ q6 q677 q672)
   let q680 := RankCircuits.Cash.Proof.node q677 q672
   have q681 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ q601) q680
   have q682 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q679 q681
   have q683 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q571 (⟨0, 32, 0⟩) (⟨0, 16, 0⟩) (⟨0, 48, 0⟩) rfl
   have q684 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q682 q683 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q685 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q652 (RankCircuits.Cash.Proof.heqMul _ _ _ q667 q675) q684
   have q686 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q601 (⟨30, 0, 0⟩) (⟨0, 30, 0⟩) rfl
   have q687 := @RankCircuits.Cash.Proof.left1 ℝ _ q594 (RankCircuits.Cash.Proof.leaf ⟨30, 0, 0⟩ q601) (RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ q601) RankCircuits.Cash.Proof.z q594 q686 (@RankCircuits.Cash.Proof.azr ℝ q6 q594)
   have q688 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q687 (@RankCircuits.Cash.Proof.aj ℝ q6 q594 q680)
   have q689 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q571 (⟨0, 8, 0⟩) (⟨0, 48, 0⟩) (⟨0, 56, 0⟩) rfl
   let q690 := RankCircuits.Cash.Proof.leaf ⟨0, 56, 0⟩ q571
   have q691 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q689 (@RankCircuits.Cash.Proof.aj ℝ q6 q621 q690)
   let q692 := RankCircuits.Cash.Proof.node q594 q680
   let q693 := RankCircuits.Cash.Proof.node q621 q690
   have q694 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q688 q691 (@RankCircuits.Cash.Proof.aj ℝ q6 q692 q693)
   have q695 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q597 q620) (RankCircuits.Cash.Proof.node q692 q693)
   have q696 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q694 q695
   have q697 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q624 q685 q696
   let q699 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q220 q460) q14
   have q700 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q219 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q701 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q219
   have q702 := @RankCircuits.Cash.Proof.both ℝ _ q701 q177 q220 q460 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q700 q173 q166
   let q703 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   have q704 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q702 (@RankCircuits.Cash.Proof.azl ℝ q6 q703)
   have q705 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q215 q65 q17 q20 (@RankCircuits.Cash.Proof.aj ℝ q6 q220 q460) q704
   have q706 := @RankCircuits.Cash.L.weaken ℝ _ q12 1 3 rfl (RankCircuits.Cash.L.refute _ _ q182)
   have q707 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q219 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q708 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q172 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q709 := @RankCircuits.Cash.Proof.both ℝ _ q220 q460 q701 q177 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q707 q708 q166
   have q710 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q711 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q220 q460) q14 (RankCircuits.Cash.Proof.node q701 q177) q703 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q709 q710 q166
   have q713 := fun (q698 : RankCircuits.Cash.L.D q699 3) => RankCircuits.Cash.L.orClash _ _ _ _ q705 q706 (RankCircuits.Cash.L.negD _ _ _ q711 q698)
   have q714 := @RankCircuits.Cash.L.unpackD ℝ q6 q699 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q713)
   have q715 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q13) (@Eq.refl Bool true)
   have q716 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q219) (@Eq.refl Bool true)
   have q717 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q172) rfl
   have q718 := @RankCircuits.Cash.Proof.mulL ℝ _ q220 q460 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q701 q177 (RankCircuits.Cash.Proof.node q701 q177) q716 q717 (@RankCircuits.Cash.Proof.aj ℝ q6 q701 q177)
   have q719 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q701 q177) q703
   have q720 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q718 q715 q719
   have q721 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q244 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q722 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q244 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q723 := @RankCircuits.Cash.Proof.left1 ℝ _ q468 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q244) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q244) RankCircuits.Cash.Proof.z q468 q722 (@RankCircuits.Cash.Proof.azr ℝ q6 q468)
   have q724 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q250 q467 q106 q721 q723
   have q725 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q724)
   have q726 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨120, 0, 0⟩) (⟨120, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q465) rfl
   have q727 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨120, 0, 0⟩) (⟨0, 240, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q244) rfl
   let q728 := RankCircuits.Cash.Proof.leaf ⟨120, 0, 0⟩ q465
   have q729 := @RankCircuits.Cash.Proof.aj ℝ q6 q728 (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ q244)
   have q730 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q726 q727 q729
   have q731 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q714 q720) (RankCircuits.Cash.Proof.heqMul _ _ _ q725 q730) (@RankCircuits.Cash.Proof.left1 ℝ _ _ q703 _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ q728 _ q703 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q703 q728) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q732 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 248775⟩) rfl
   have q733 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q734 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl
   have q735 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨15625, 0, 0⟩) rfl
   have q736 := @RankCircuits.Cash.Proof.epsL ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q737 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q736 rfl
   have q738 := @RankCircuits.Cash.Proof.epsL ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q739 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q738 (@Eq.refl Bool true)
   have q740 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 248776, 0⟩)
     (⟨248776, 0, 0⟩) rfl
   have q741 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q742 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q740 q741
   have q743 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q198 q733 q734 q735 q737 q739 q742 (@Eq.refl Bool true)
   have q744 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨17857, 0, 0⟩)
     (⟨0, 17857, 0⟩) rfl
   have q745 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q740 q744 q166
   have q746 := RankCircuits.Cash.L.negD _ _ 1 q745 (RankCircuits.Cash.L.packD _ _ q743)
   have q747 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 248775⟩) (⟨1, 0, 0⟩) q204 rfl
   have q748 := @RankCircuits.Cash.Proof.epsR ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q749 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 17857, 0⟩) (⟨1, 0, 248775⟩) (⟨0, 17857, 248775⟩) q748 (@Eq.refl Bool true)
   have q750 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q751 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q747 q749 q750
   have q752 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q732 q751 q746
   have q753 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 17857, 248775⟩)
     (⟨17857, 0, 248775⟩) rfl
   have q754 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q387 q753 q166
   have q755 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q754 q752)
   have q756 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨101998160, 0, 17856⟩) rfl
   have q757 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨101998160, 0, 17856⟩) (⟨0, 101998160, 17856⟩) q204 rfl
   have q758 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 248775⟩) (⟨101998160, 0, 17856⟩) (⟨410, 0, 0⟩) q748 rfl
   have q759 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 101998160, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨410, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q760 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q757 q758 q759
   have q761 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q755 q756 q760
   have q762 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q731 q761 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q701 q177 _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q177 _) (@RankCircuits.Cash.Proof.aj ℝ _ q701 _)) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q763 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q2))
   have q764 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ q245 _ (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q572 _ q574 q585)
     (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q252 q245 q249 q335) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q245)) q763
   have q765 := RankCircuits.Cash.L.negD _ _ 4 (@RankCircuits.Cash.Proof.both ℝ _ q245 _ q252 q572 _ _ _ q253 q577 q166) (RankCircuits.Cash.L.packD _ _ q764)
   have q766 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q252 q572) RankCircuits.Cash.Proof.Kind.eq q765
   have q767 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨470, 0, 0⟩) (⟨470, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q244) rfl
   have q768 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨470, 0, 0⟩) (⟨470, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q571) rfl
   have q769 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q767 q768 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q771 := @RankCircuits.Cash.L.linkOne ℝ q6 RankCircuits.Cash.L.Rules.realLaw
   have q772 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl
   have q773 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q23 rfl
   have q774 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
     (⟨6, 0, 0⟩) rfl
   have q775 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl
   have q776 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q23 rfl
   have q777 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨3, 0, 0⟩) rfl
   have q778 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q23 rfl
   have q779 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨2, 0, 0⟩) rfl
   have q780 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q198 q198 q734 q734 q778 q779
   have q781 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q780 q198 q775 q734 q776 q777
   have q782 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q781 q781 q772 q772 q773 q774
   have q783 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨64, 0, 0⟩) rfl
   have q784 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q23 rfl
   have q785 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q782 q733 q783 q735 q784 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q786 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 999999⟩) rfl
   have q787 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1000000, 0, 0⟩) rfl
   have q788 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
   have q789 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
   have q790 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q791 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q789 q790 q166
   have q792 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q771 q785 q786 q787 q788 q791
   have q793 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q23 rfl
   have q794 := @RankCircuits.Cash.L.topD ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q795 := RankCircuits.Cash.L.posScaleD _ _ _ _ q786 q793 q794
   have q796 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
   have q797 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q23 rfl
   have q798 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 1000000) q797
   have q799 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q798 q793
   have q800 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 1 1000000) q799
   have q801 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q800 q116 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q802 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q801 (And.right (ssmall e))
   have q803 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q114) rfl
   have q804 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q788 q803 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q805 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q787 q804 (RankCircuits.Cash.L.packD _ _ q802)
   have q806 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q114 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
   have q807 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q393 q806 q166
   have q808 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q23 rfl
   have q809 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q114) rfl
   have q810 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q808 q809 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q811 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q786 q810 (RankCircuits.Cash.L.negD _ _ _ q807 q805)
   have q812 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨6, 0, 0⟩) rfl
   have q813 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q204 rfl
   have q814 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q571) rfl
   have q815 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) q748 rfl
   have q816 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q572
   have q817 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q815 q814 q816
   have q818 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q572)
   have q819 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q813 q817 q818
   have q821 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
   have q822 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q114)
   have q823 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q821 q822
   have q824 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
   have q825 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q826 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q825 (@RankCircuits.Cash.Proof.azl ℝ q6 q572)
   have q827 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q824 q826 (@RankCircuits.Cash.Proof.azl ℝ q6 q572)
   have q829 := fun (q770 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q571))) 1) => have q820 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q812 q819 q770 :);
     (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q575 q792 q823 q827 1 _ _ _ (RankCircuits.Cash.L.packD _ _ q46) q795 q811 q820 (@Eq.refl Bool true) :)
   have q830 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q571 (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
   have q831 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
   have q832 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q831 q830 q166
   have q833 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q387 q832 q166
   have q834 := RankCircuits.Cash.L.negD _ _ _ q833 (RankCircuits.Cash.L.refute _ _ q829)
   have q835 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ q571))) RankCircuits.Cash.Proof.Kind.ge q834
   have q836 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨2460, 0, 0⟩) rfl
   have q837 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2460, 0, 0⟩) (⟨0, 2460, 0⟩) q204 rfl
   have q838 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨2460, 0, 0⟩) (⟨0, 410, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q571) rfl
   have q839 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨2460, 0, 0⟩) (⟨0, 410, 0⟩) q748 rfl
   let q840 := RankCircuits.Cash.Proof.leaf ⟨0, 410, 0⟩ q571
   have q841 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 410, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q840
   have q842 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q839 q838 q841
   have q843 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 2460, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 410, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q840)
   have q844 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q837 q842 q843
   have q845 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q835 q836 q844
   have q846 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q571 (⟨470, 0, 0⟩) (⟨0, 410, 0⟩) (⟨60, 0, 0⟩) rfl
   let q847 := RankCircuits.Cash.Proof.leaf ⟨470, 0, 0⟩ q244
   let q848 := RankCircuits.Cash.Proof.leaf ⟨60, 0, 0⟩ q571
   have q849 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q846 (@RankCircuits.Cash.Proof.aj ℝ q6 q847 q848)
   let q850 := RankCircuits.Cash.Proof.node q847 q848
   have q851 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 410, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q850
   have q852 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q849 q851
   have q853 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 2460, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 410, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q850)
   have q854 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q852 q853
   have q855 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q766 q769) q845 q854
   have q856 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q326 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q857 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q326 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q858 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q301)
   have q859 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q857 q858
   have q860 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q328 q300 q74 q856 q859
   have q861 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q301 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q862 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q326) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q301) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q326) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q301) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q857 q861 q166
   have q863 := RankCircuits.Cash.L.negD _ _ 4 q862 (RankCircuits.Cash.L.packD _ _ q860)
   have q864 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q326) rfl
   have q865 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q301) (@Eq.refl Bool true)
   let q866 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q301
   have q867 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q864 q865 (@RankCircuits.Cash.Proof.aj ℝ q6 q330 q866)
   have q868 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q401 q867 q863
   have q869 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q330 q866) RankCircuits.Cash.Proof.Kind.eq q868
   have q870 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q326) rfl
   have q871 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q301) rfl
   let q872 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q326
   have q873 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q870 q871 (@RankCircuits.Cash.Proof.aj ℝ q6 q872 q305)
   let q875 := RankCircuits.Cash.Proof.node q506 (RankCircuits.Cash.Proof.node q572 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q487))
   have q876 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q505 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q877 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q487)
   have q878 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q577 q877
   have q879 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q876 q878 q877
   have q880 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q501 q575 q486 q30 (@RankCircuits.Cash.Proof.aj ℝ q6 q506 q572) q879
   have q881 := @RankCircuits.Cash.L.weaken ℝ _ q29 1 3 rfl (RankCircuits.Cash.L.refute _ _ q58)
   have q882 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q505 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q883 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q487 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q884 := @RankCircuits.Cash.Proof.both ℝ _ q572 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q487) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q571) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 0⟩ q487) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q585 q883 q166
   have q885 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q882 q884 q166
   have q887 := fun (q874 : RankCircuits.Cash.L.D q875 3) => RankCircuits.Cash.L.orClash _ _ _ _ q880 q881 (RankCircuits.Cash.L.negD _ _ _ q885 q874)
   have q888 := @RankCircuits.Cash.L.unpackD ℝ q6 q875 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q887)
   have q889 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q505) rfl
   have q890 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q571) rfl
   have q891 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q487) rfl
   let q892 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q571
   let q893 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q487
   have q894 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q890 q891 (@RankCircuits.Cash.Proof.aj ℝ q6 q892 q893)
   let q895 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q505
   have q896 := @RankCircuits.Cash.Proof.aj ℝ q6 q895 (RankCircuits.Cash.Proof.node q892 q893)
   have q897 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q889 q894 q896
   have q898 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q869 q873) (RankCircuits.Cash.Proof.heqMul _ _ _ q888 q897) (@RankCircuits.Cash.Proof.both ℝ _ q872 q305 q895 _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q872 q895) (@RankCircuits.Cash.Proof.right1 ℝ _ q892 q893 q305 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q305 q893) (@RankCircuits.Cash.Proof.aj ℝ _ q892 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q899 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q571 (⟨60, 0, 0⟩) (⟨0, 4, 0⟩) (⟨56, 0, 0⟩) rfl
   let q900 := RankCircuits.Cash.Proof.leaf ⟨56, 0, 0⟩ q571
   have q901 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q899 (@RankCircuits.Cash.Proof.aj ℝ q6 q847 q900)
   let q902 := RankCircuits.Cash.Proof.node q847 q900
   let q903 := RankCircuits.Cash.Proof.node q305 q893
   have q904 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q901 (@RankCircuits.Cash.Proof.aj ℝ q6 q902 q903)
   let q905 := RankCircuits.Cash.Proof.node q902 q903
   have q906 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 410, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q905
   have q907 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q904 q906
   have q908 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 2460, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q872
   let q909 := RankCircuits.Cash.Proof.node q872 (RankCircuits.Cash.Proof.leaf ⟨0, 2460, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q910 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q908 (@RankCircuits.Cash.Proof.aj ℝ q6 q909 q895)
   have q911 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q909 q895) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 410, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
     (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q905)
   have q912 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q910 q907 q911
   have q913 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q855 q898 q912
   have q914 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 101998160, 17856⟩)
     (⟨0, 2460, 0⟩) (⟨0, 145926380, 17856⟩) rfl
   have q915 := @RankCircuits.Cash.Proof.aj ℝ q6 q872 (RankCircuits.Cash.Proof.leaf ⟨0, 145926380, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q916 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q914 q915
   let q917 := RankCircuits.Cash.Proof.node q872 (RankCircuits.Cash.Proof.leaf ⟨0, 145926380, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   let q918 := RankCircuits.Cash.Proof.node q177 q895
   have q919 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q916 (@RankCircuits.Cash.Proof.aj ℝ q6 q177 q895) (@RankCircuits.Cash.Proof.aj ℝ q6 q917 q918)
   have q920 := @RankCircuits.Cash.Proof.aj ℝ q6 q701 (RankCircuits.Cash.Proof.node q917 q918)
   have q921 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q919 q920
   have q922 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨410, 0, 0⟩)
     (⟨0, 410, 0⟩) rfl
   let q923 := RankCircuits.Cash.Proof.node q703 q728
   have q924 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q922 (@RankCircuits.Cash.Proof.azr ℝ q6 q923)
   have q925 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q244 (⟨0, 240, 0⟩) (⟨470, 0, 0⟩) (⟨230, 0, 0⟩) rfl
   let q926 := RankCircuits.Cash.Proof.leaf ⟨230, 0, 0⟩ q244
   have q927 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q925 (@RankCircuits.Cash.Proof.aj ℝ q6 q926 q900)
   let q928 := RankCircuits.Cash.Proof.node q926 q900
   have q929 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q927 (@RankCircuits.Cash.Proof.aj ℝ q6 q928 q903)
   have q930 := @RankCircuits.Cash.Proof.aj ℝ q6 q923 (RankCircuits.Cash.Proof.node q928 q903)
   have q931 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q924 q929 q930
   have q932 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q921 q931 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q933 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q762 q913 q932
   have q934 := @RankCircuits.Cash.Proof.ajs ℝ q6 q620 (RankCircuits.Cash.Proof.leaf ⟨0, 145926380, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   let q935 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 145926380, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q620
   have q936 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q934 (@RankCircuits.Cash.Proof.aj ℝ q6 q872 q935)
   let q937 := RankCircuits.Cash.Proof.node q872 q935
   have q938 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q936 (@RankCircuits.Cash.Proof.aj ℝ q6 q597 q937)
   let q939 := RankCircuits.Cash.Proof.node q597 q937
   have q940 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q938 (@RankCircuits.Cash.Proof.aj ℝ q6 q939 q918)
   have q941 := @RankCircuits.Cash.Proof.aj ℝ q6 q701 (RankCircuits.Cash.Proof.node q939 q918)
   have q942 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q940 q941
   have q943 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q244 (⟨0, 30, 0⟩) (⟨230, 0, 0⟩) (⟨200, 0, 0⟩) rfl
   have q944 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q571 (⟨0, 56, 0⟩) (⟨56, 0, 0⟩) rfl
   have q945 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q943 q944 (@RankCircuits.Cash.Proof.azr ℝ _ _)
   let q946 := RankCircuits.Cash.Proof.leaf ⟨200, 0, 0⟩ q244
   have q947 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q945 (@RankCircuits.Cash.Proof.aj ℝ q6 q946 q903)
   let q948 := RankCircuits.Cash.Proof.node q946 q903
   have q949 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q947 (@RankCircuits.Cash.Proof.aj ℝ q6 q923 q948)
   have q950 := @RankCircuits.Cash.Proof.aj ℝ q6 q692 (RankCircuits.Cash.Proof.node q923 q948)
   have q951 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q949 q950
   have q952 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q942 q951 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q953 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q697 q933 q952
   have q954 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q314 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q955 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q326 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q956 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨145926380, 0, 17856⟩)
     (⟨0, 145926380, 17856⟩) rfl
   have q957 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q405 (⟨30, 0, 0⟩) (⟨0, 30, 0⟩) rfl
   have q958 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q956 q957 q166
   have q959 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q955 q958 q166
   have q960 := @RankCircuits.Cash.Proof.both ℝ _ q321 (RankCircuits.Cash.Proof.node q347 q549) q597 q937 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q954 q959 q166
   have q961 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q505 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q962 := @RankCircuits.Cash.Proof.both ℝ _ q460 q512 q177 q895 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q708 q961 q166
   have q963 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q321 (RankCircuits.Cash.Proof.node q347 q549))
     (RankCircuits.Cash.Proof.node q460 q512) q939 q918 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q960 q962 q166
   have q964 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q707 q963 q166
   have q965 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q502 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
   have q966 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q8 (⟨0, 16, 0⟩) (⟨15, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q967 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q311 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
   have q968 := @RankCircuits.Cash.Proof.both ℝ _ q370 q322 q677 q672 q354 RankCircuits.Cash.Proof.z q354 q966 q967 (@RankCircuits.Cash.Proof.azr ℝ q6 q354)
   have q969 := @RankCircuits.Cash.Proof.both ℝ _ q513 q528 q594 q680 RankCircuits.Cash.Proof.z q354 q354 q965 q968 (@RankCircuits.Cash.Proof.azl ℝ q6 q354)
   have q970 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q465 (⟨0, 120, 0⟩) (⟨120, 0, 0⟩) rfl
   have q971 := @RankCircuits.Cash.Proof.right1 ℝ _ q703 q728 q480 RankCircuits.Cash.Proof.z q703 q970 (@RankCircuits.Cash.Proof.azr ℝ q6 q703)
   have q972 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q244 (⟨0, 200, 0⟩) (⟨200, 0, 0⟩) rfl
   have q973 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q487 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q974 := @RankCircuits.Cash.Proof.both ℝ _ q304 q497 q305 q893 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q303 q973 q166
   have q975 := @RankCircuits.Cash.Proof.both ℝ _ q562 q531 q946 q903 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q972 q974 q166
   have q976 := @RankCircuits.Cash.Proof.both ℝ _ q480 q564 q923 q948 q703 RankCircuits.Cash.Proof.z q703 q971 q975 (@RankCircuits.Cash.Proof.azr ℝ q6 q703)
   have q977 := @RankCircuits.Cash.Proof.both ℝ _ q535 (RankCircuits.Cash.Proof.node q480 q564) q692 (RankCircuits.Cash.Proof.node q923 q948) q354 q703 (RankCircuits.Cash.Proof.node q354 q703) q969 q976
     (@RankCircuits.Cash.Proof.aj ℝ q6 q354 q703)
   have q978 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q964 q977 (@RankCircuits.Cash.Proof.azl ℝ _ _)
   have q979 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q569 q953 q978
   have q980 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q629 q710 q166
   have q982 := fun (q1 : ¬q3 ^ 30 ≤ q2 ^ 60 * q4) => have q193 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q192 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q195 := (fun
     (q5 : RankCircuits.Cash.L.D q15 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q16 q17 (@RankCircuits.Cash.Proof.left1 ℝ _ q7 _ q12 _ q7 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q11 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q7))
     (@RankCircuits.Cash.Proof.left1 ℝ _ q9 q14 _ _ q9 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q13 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q9)) _ _ 1 _ (@RankCircuits.Cash.L.topD ℝ q6 q7) (RankCircuits.Cash.L.refute _ _ q182)
     (RankCircuits.Cash.L.packD _ _ q193) q5 rfl :); have q196 := (@RankCircuits.Cash.L.unpackD ℝ q6 q15 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q195) :);
     have q981 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q196 q979 q980 :); (RankCircuits.Cash.Proof.hfalse q981 :)
   exact Classical.byContradiction q982)

set_option maxHeartbeats 4000000 in
theorem ratio_min (k : T.Key) : e.s⁻¹ ^ 300 ≤ T.Ry / T.Rx k := by
  rw [le_div_iff₀ (show 0 < T.Rx k from over_pos _)]
  unfold Ry over
  refine le_trans ?_ (le_mul_of_one_le_left (radius_nonneg _) (by (set_option backward.isDefEq.respectTransparency false in
                                                                   have q4 := fun (q1 : ¬1 ≤ 1 + e.s ^ 50) => have q2 : ((1 + e.s ^ 50) : ℝ) < 1 := ((not_le.mp q1) :);
                                                                     (lt_irrefl _ (by linear_combination (mul_self_nonneg (e.s ^ 25)) + q2 : (0 : ℝ) < 0) :)
                                                                   exact Classical.byContradiction q4)))
  exact (mul_le_mul_of_nonneg_left (T.rx_small k) (by positivity)).trans
    ((by (set_option backward.isDefEq.respectTransparency false in
          let q2 := e.s
          let q3 := q2⁻¹
          let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
          let q6 := RankCircuits.Cash.Proof.pre q3 500 RankCircuits.Cash.Proof.eps
          let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
          let q8 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps
          let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
          let q10 := RankCircuits.Cash.Proof.pre q3 325 RankCircuits.Cash.Proof.eps
          let q11 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10
          let q12 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q11) 1 RankCircuits.Cash.Proof.eps
          let q13 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12
          have q14 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q11
          have q15 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q7
          have q17 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
          have q18 := RankCircuits.Cash.Proof.preB q3 _ _ _ 250 250 q17
          have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
          let q21 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 250 RankCircuits.Cash.Proof.eps)
          have q22 := RankCircuits.Cash.Proof.preB q3 _ _ _ 125 125 q17
          have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
          let q25 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 125 RankCircuits.Cash.Proof.eps)
          have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 124 1 q17) rfl
          let q28 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 124 RankCircuits.Cash.Proof.eps)
          have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 62 62 q17) rfl
          let q31 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 62 RankCircuits.Cash.Proof.eps)
          have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 31 31 q17) rfl
          let q34 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 31 RankCircuits.Cash.Proof.eps)
          have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 30 1 q17) rfl
          let q37 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 30 RankCircuits.Cash.Proof.eps)
          have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 15 15 q17) rfl
          let q40 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 15 RankCircuits.Cash.Proof.eps)
          have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 14 1 q17) rfl
          let q43 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 14 RankCircuits.Cash.Proof.eps)
          have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 7 7 q17) rfl
          let q46 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 7 RankCircuits.Cash.Proof.eps)
          have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 1 q17) rfl
          let q49 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 6 RankCircuits.Cash.Proof.eps)
          have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 3 q17) rfl
          let q52 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 3 RankCircuits.Cash.Proof.eps)
          have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q17) rfl
          let q55 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps)
          have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q17) rfl
          have q58 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q2)
          let q64 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
          have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q66 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q65
          have q67 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q64)
          have q68 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q66 q67
          have q70 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
            (@RankCircuits.Cash.Proof.normZero ℝ q5) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (ssmall e))
          have q71 := RankCircuits.Cash.L.negD _ _ 1 q65 (RankCircuits.Cash.L.packD _ _ q70)
          have q73 := fun (q63 : q2 ≤ 0) => have q69 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q68 q63 :); have q72 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q69) q71 :);
            (RankCircuits.Cash.L.botD _ q72 :)
          have q74 := fun (q57 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps)) 6) => have q62 := (fun (q59 : 0 < q2⁻¹) =>
            have q60 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q2 q2 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)
            (@RankCircuits.Cash.Proof.normAtom ℝ _ q2) (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _))
            (@RankCircuits.Cash.Proof.azr ℝ _ _)) q59 :); have q61 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q60) q57 :); (RankCircuits.Cash.L.botD _ q61 :) :); (Or.elim (And.left (And.right q58)) q62 q73 :)
          have q76 := fun (q54 : RankCircuits.Cash.L.D q55 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q56 _ _ _ (RankCircuits.Cash.L.refute _ _ q74) (RankCircuits.Cash.L.refute _ _ q74) q54 rfl
          have q78 := fun (q51 : RankCircuits.Cash.L.D q52 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q53 _ _ _ (RankCircuits.Cash.L.refute _ _ q76) (RankCircuits.Cash.L.refute _ _ q74) q51 rfl
          have q80 := fun (q48 : RankCircuits.Cash.L.D q49 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q50 _ _ _ (RankCircuits.Cash.L.refute _ _ q78) (RankCircuits.Cash.L.refute _ _ q78) q48 rfl
          have q82 := fun (q45 : RankCircuits.Cash.L.D q46 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q47 _ _ _ (RankCircuits.Cash.L.refute _ _ q80) (RankCircuits.Cash.L.refute _ _ q74) q45 rfl
          have q84 := fun (q42 : RankCircuits.Cash.L.D q43 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q44 _ _ _ (RankCircuits.Cash.L.refute _ _ q82) (RankCircuits.Cash.L.refute _ _ q82) q42 rfl
          have q86 := fun (q39 : RankCircuits.Cash.L.D q40 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q41 _ _ _ (RankCircuits.Cash.L.refute _ _ q84) (RankCircuits.Cash.L.refute _ _ q74) q39 rfl
          have q88 := fun (q36 : RankCircuits.Cash.L.D q37 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q38 _ _ _ (RankCircuits.Cash.L.refute _ _ q86) (RankCircuits.Cash.L.refute _ _ q86) q36 rfl
          have q90 := fun (q33 : RankCircuits.Cash.L.D q34 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q35 _ _ _ (RankCircuits.Cash.L.refute _ _ q88) (RankCircuits.Cash.L.refute _ _ q74) q33 rfl
          have q92 := fun (q30 : RankCircuits.Cash.L.D q31 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q32 _ _ _ (RankCircuits.Cash.L.refute _ _ q90) (RankCircuits.Cash.L.refute _ _ q90) q30 rfl
          have q94 := fun (q27 : RankCircuits.Cash.L.D q28 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q29 _ _ _ (RankCircuits.Cash.L.refute _ _ q92) (RankCircuits.Cash.L.refute _ _ q92) q27 rfl
          have q96 := fun (q24 : RankCircuits.Cash.L.D q25 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ _ _ (RankCircuits.Cash.L.refute _ _ q94) (RankCircuits.Cash.L.refute _ _ q74) q24 rfl
          have q98 := fun (q20 : RankCircuits.Cash.L.D q21 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q23 _ _ _ (RankCircuits.Cash.L.refute _ _ q96) (RankCircuits.Cash.L.refute _ _ q96) q20 rfl
          have q100 := fun (q16 : RankCircuits.Cash.L.D q7 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q19 _ _ _ (RankCircuits.Cash.L.refute _ _ q98) (RankCircuits.Cash.L.refute _ _ q98) q16 rfl
          have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q17) rfl
          have q102 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 1 _ q55 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q56) q101
          have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 4 q17) rfl
          have q104 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q102 q103
          have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 8 1 q17) rfl
          have q106 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q104 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q105
          have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 9 9 q17) rfl
          have q108 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q106 q107
          have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 18 18 q17) rfl
          have q110 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q108 q109
          have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 36 1 q17) rfl
          have q112 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q110 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q111
          have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 37 37 q17) rfl
          have q114 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q112 q113
          have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 74 1 q17) rfl
          have q116 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q114 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q115
          have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 75 75 q17) rfl
          have q118 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q116 q117
          have q119 := RankCircuits.Cash.Proof.preB q3 _ _ _ 150 150 q17
          have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q119 rfl
          have q121 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q118 q120
          have q122 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q3 2 q55 _ q52 (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 1 _ q55 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _
            (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3)) q56) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q53) q50
          have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 6 q17) rfl
          have q124 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q122 q123
          have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 12 12 q17) rfl
          have q126 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q124 q125
          have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 24 1 q17) rfl
          have q128 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q126 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q127
          have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 300 25 q17) rfl
          have q130 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q121 q128 q129
          have q131 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q3 14 q43 _ q40 (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 7 q46 q43 (@RankCircuits.Cash.Proof.powSucc ℝ _ q3 6 q49 _ q46 q122
            (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q47) q44) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q41) q38
          have q132 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q131 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q35
          have q133 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q132 q32
          have q134 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q133 q29
          have q135 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q134 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q26
          have q136 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q135 q23
          have q137 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q136 q19
          have q138 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q139 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q130 (RankCircuits.Cash.Proof.normNeg _ _ _ q137 q138) (@RankCircuits.Cash.Proof.ajs ℝ _ q11 _)
          have q141 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q142 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q143 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
          have q144 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q141 q142 q143
          have q146 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q147 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q138 q146 q143
          have q148 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q141 (@RankCircuits.Cash.Proof.azl ℝ q5 q11)
          have q149 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          let q150 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12
          have q151 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q149 (@RankCircuits.Cash.Proof.azl ℝ q5 q150)
          have q152 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q153 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q154 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q152 q153 q143
          have q159 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
          have q160 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
          have q161 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q162 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
          have q163 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q161 q162
          have q164 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q160 q163)
          have q165 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q17 rfl
          have q166 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
          have q167 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q166 rfl
          have q168 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q165 q167 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
          have q169 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q159 q168 q164
          have q170 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre
            (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q169
          have q171 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨427504694996232486039, 0, 2550999999⟩) rfl
          have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨427504694996232486039, 0, 2550999999⟩) (⟨427504694996232486039, 0, 2550999999⟩) q17 rfl
          have q173 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨427504694996232486039, 0, 2550999999⟩) (⟨0, 616758895028100, 2550⟩) q166 rfl
          have q174 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q172 q173 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
          have q175 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q170 q171 q174
          have q176 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q34
          have q177 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q31
          let q178 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q34) 1 RankCircuits.Cash.Proof.eps
          have q179 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q178 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
          have q180 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q178 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
          let q181 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q31) 1 RankCircuits.Cash.Proof.eps
          let q182 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q181
          have q183 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q180 (@RankCircuits.Cash.Proof.azr ℝ q5 q182)
          have q184 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q176 q177 q32 q179 q183
          have q185 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q184)
          have q186 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q181) (@Eq.refl Bool true)
          have q187 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q178) (@Eq.refl Bool true)
          let q188 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q181
          let q189 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q178
          have q190 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q186 q187 (@RankCircuits.Cash.Proof.aj ℝ q5 q188 q189)
          let q192 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 75 RankCircuits.Cash.Proof.eps)
          let q193 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q192) 1 RankCircuits.Cash.Proof.eps
          let q194 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q193
          let q195 := RankCircuits.Cash.Proof.pre (Real.log q3) 1 RankCircuits.Cash.Proof.eps
          let q196 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q195
          let q197 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 74 RankCircuits.Cash.Proof.eps)
          let q198 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q197) 1 RankCircuits.Cash.Proof.eps
          let q199 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q194 q196) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q198)
          have q200 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q197
          have q201 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q192
          have q202 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Real.log q3)
          have q203 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q202
          let q204 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q198
          let q205 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q195
          have q206 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q195 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q207 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q206 (@RankCircuits.Cash.Proof.azr ℝ q5 q194)
          have q208 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q198 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q209 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q194 q196) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q198) q205 q204 q194 RankCircuits.Cash.Proof.z q194 q207 q208 (@RankCircuits.Cash.Proof.azr ℝ q5 q194)
          have q210 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q200 q203 q201 q115 (@RankCircuits.Cash.Proof.ajs ℝ q5 q204 q205) q209
          let q214 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 37 RankCircuits.Cash.Proof.eps)
          let q216 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 36 RankCircuits.Cash.Proof.eps)
          let q218 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 18 RankCircuits.Cash.Proof.eps)
          let q220 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 9 RankCircuits.Cash.Proof.eps)
          let q222 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 8 RankCircuits.Cash.Proof.eps)
          let q224 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 4 RankCircuits.Cash.Proof.eps)
          have q226 := fun (q223 : RankCircuits.Cash.L.D q224 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q101 _ _ _ (RankCircuits.Cash.L.refute _ _ q76) (RankCircuits.Cash.L.refute _ _ q76) q223 rfl
          have q228 := fun (q221 : RankCircuits.Cash.L.D q222 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q103 _ _ _ (RankCircuits.Cash.L.refute _ _ q226) (RankCircuits.Cash.L.refute _ _ q226) q221 rfl
          have q230 := fun (q219 : RankCircuits.Cash.L.D q220 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q105 _ _ _ (RankCircuits.Cash.L.refute _ _ q228) (RankCircuits.Cash.L.refute _ _ q74) q219 rfl
          have q232 := fun (q217 : RankCircuits.Cash.L.D q218 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q107 _ _ _ (RankCircuits.Cash.L.refute _ _ q230) (RankCircuits.Cash.L.refute _ _ q230) q217 rfl
          have q234 := fun (q215 : RankCircuits.Cash.L.D q216 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q109 _ _ _ (RankCircuits.Cash.L.refute _ _ q232) (RankCircuits.Cash.L.refute _ _ q232) q215 rfl
          have q236 := fun (q213 : RankCircuits.Cash.L.D q214 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q111 _ _ _ (RankCircuits.Cash.L.refute _ _ q234) (RankCircuits.Cash.L.refute _ _ q74) q213 rfl
          have q238 := fun (q212 : RankCircuits.Cash.L.D q197 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q113 _ _ _ (RankCircuits.Cash.L.refute _ _ q236) (RankCircuits.Cash.L.refute _ _ q236) q212 rfl
          have q240 := fun (q211 : RankCircuits.Cash.L.D q192 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q115 _ _ _ (RankCircuits.Cash.L.refute _ _ q238) (RankCircuits.Cash.L.refute _ _ q74) q211 rfl
          have q241 := @RankCircuits.Cash.L.weaken ℝ _ q192 1 3 rfl (RankCircuits.Cash.L.refute _ _ q240)
          have q243 := fun (q191 : RankCircuits.Cash.L.D q199 3) => RankCircuits.Cash.L.orClash _ _ _ _ q210 q241 q191
          have q244 := @RankCircuits.Cash.L.unpackD ℝ q5 q199 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q243)
          have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q198) rfl
          have q246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q193) (@Eq.refl Bool true)
          have q247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q195) rfl
          let q248 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q193
          let q249 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q195
          have q250 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q246 q247 (@RankCircuits.Cash.Proof.aj ℝ q5 q248 q249)
          let q251 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q198
          have q252 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q248 q249) q251
          have q253 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q250 q245 q252
          have q254 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q185 q190) (RankCircuits.Cash.Proof.heqMul _ _ _ q244 q253) (@RankCircuits.Cash.Proof.both ℝ _ q188 q189 _ q251 _ _ _
            (@RankCircuits.Cash.Proof.right0 ℝ _ q248 q249 q188 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q188 q248) (@RankCircuits.Cash.Proof.aj ℝ _ _ q249)) (@RankCircuits.Cash.Proof.ajs ℝ _ q189 q251) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
          have q255 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q2))
          have q256 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q195 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q257 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Real.log q2)
          let q258 := RankCircuits.Cash.Proof.pre (Real.log q2) 1 RankCircuits.Cash.Proof.eps
          have q259 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q258 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          let q260 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q258
          have q261 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q257 q259) (RankCircuits.Cash.Proof.normNeg _ _ _ q202 q256) (@RankCircuits.Cash.Proof.ajs ℝ q5 q260 q196)
          have q262 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q261 q255
          have q263 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q258 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q264 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q206 q263 q143
          have q265 := RankCircuits.Cash.L.negD _ _ 4 q264 (RankCircuits.Cash.L.packD _ _ q262)
          let q266 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q258
          have q267 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q205 q266) RankCircuits.Cash.Proof.Kind.eq q265
          have q268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨175, 0, 0⟩) (⟨175, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q195) rfl
          have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨175, 0, 0⟩) (⟨175, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q258) rfl
          have q270 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q268 q269 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
          have q271 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q224
          have q272 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q222
          let q273 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q224) 1 RankCircuits.Cash.Proof.eps
          have q274 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q273 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
          have q275 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q273 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
          let q276 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q222) 1 RankCircuits.Cash.Proof.eps
          let q277 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q276
          have q278 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q275 (@RankCircuits.Cash.Proof.azr ℝ q5 q277)
          have q279 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q271 q272 q103 q274 q278
          have q280 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q279)
          have q281 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q276) (@Eq.refl Bool true)
          have q282 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 32, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q273) (@Eq.refl Bool true)
          let q283 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q276
          have q284 := @RankCircuits.Cash.Proof.aj ℝ q5 q283 (RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q273)
          have q285 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q281 q282 q284
          have q286 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q55
          let q287 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q55) 1 RankCircuits.Cash.Proof.eps
          have q288 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q287 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
          have q289 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q287 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
          have q290 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q273)
          have q291 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q289 q290
          have q292 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q286 q271 q101 q288 q291
          have q293 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q292)
          have q294 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q273) rfl
          have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 64, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q287) rfl
          let q296 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q287
          have q297 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q273) q296
          have q298 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q294 q295 q297
          have q299 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q280 q285) (RankCircuits.Cash.Proof.heqMul _ _ _ q293 q298) (@RankCircuits.Cash.Proof.right0 ℝ _ _ q296 _ q283 _
            (@RankCircuits.Cash.Proof.left1 ℝ _ q283 _ _ _ q283 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q273 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q283)) (@RankCircuits.Cash.Proof.aj ℝ _ q283 q296))
          have q300 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q267 q270) q299 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q283 q296 _ _ _
            (@RankCircuits.Cash.Proof.aj ℝ _ _ q283) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q296) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
          have q301 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q195 (⟨4, 0, 0⟩) (⟨175, 0, 0⟩) (⟨179, 0, 0⟩) rfl
          let q302 := RankCircuits.Cash.Proof.leaf ⟨179, 0, 0⟩ q195
          have q303 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q301 (@RankCircuits.Cash.Proof.aj ℝ q5 q302 q283)
          let q304 := RankCircuits.Cash.Proof.node q188 q248
          let q305 := RankCircuits.Cash.Proof.node q302 q283
          have q306 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q303 (@RankCircuits.Cash.Proof.aj ℝ q5 q304 q305)
          let q307 := RankCircuits.Cash.Proof.node q304 q305
          let q308 := RankCircuits.Cash.Proof.node q251 q189
          have q309 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q306 (@RankCircuits.Cash.Proof.aj ℝ q5 q307 q308)
          let q310 := RankCircuits.Cash.Proof.leaf ⟨175, 0, 0⟩ q258
          have q311 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q307 q308) (RankCircuits.Cash.Proof.node q296 q310)
          have q312 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q309 q311
          have q313 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q254 q300 q312
          have q314 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q175 q313 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q307 q308 _ _ _
            (@RankCircuits.Cash.Proof.aj ℝ _ _ q307) (@RankCircuits.Cash.Proof.aj ℝ _ _ q308)) (@RankCircuits.Cash.Proof.right1 ℝ _ q296 q310 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q310) (@RankCircuits.Cash.Proof.aj ℝ _ q296 _))
            (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
          have q315 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q49
          let q316 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 12 RankCircuits.Cash.Proof.eps)
          have q317 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q316
          let q318 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q49) 1 RankCircuits.Cash.Proof.eps
          have q319 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q318 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
          have q320 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q318 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
          let q321 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q316) 1 RankCircuits.Cash.Proof.eps
          let q322 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q321
          have q323 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q320 (@RankCircuits.Cash.Proof.azr ℝ q5 q322)
          have q324 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q315 q317 q123 q319 q323
          have q325 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q324)
          have q326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q321) (@Eq.refl Bool true)
          have q327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q318) rfl
          let q328 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q321
          have q329 := @RankCircuits.Cash.Proof.aj ℝ q5 q328 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q318)
          have q330 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q326 q327 q329
          let q332 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q46) 1 RankCircuits.Cash.Proof.eps
          let q333 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q318
          let q334 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q205 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q332)) q333
          have q335 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q46
          have q336 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q318 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          let q337 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q332
          have q338 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q206 (@RankCircuits.Cash.Proof.azl ℝ q5 q337)
          have q339 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q338 q336 (@RankCircuits.Cash.Proof.azr ℝ q5 q337)
          have q340 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q315 q203 q335 q47 (@RankCircuits.Cash.Proof.ajs ℝ q5 q333 q205) q339
          have q341 := @RankCircuits.Cash.L.weaken ℝ _ q46 1 3 rfl (RankCircuits.Cash.L.refute _ _ q82)
          have q342 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q318 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q343 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q332 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q344 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q256 q343 q143
          have q345 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q344 q342 q143
          have q347 := fun (q331 : RankCircuits.Cash.L.D q334 3) => RankCircuits.Cash.L.orClash _ _ _ _ q340 q341 (RankCircuits.Cash.L.negD _ _ _ q345 q331)
          have q348 := @RankCircuits.Cash.L.unpackD ℝ q5 q334 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q347)
          have q349 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q318) rfl
          have q350 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q195) rfl
          have q351 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q332) rfl
          have q352 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q350 q351 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
          let q353 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q195
          let q354 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q332
          have q355 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q353 q354) (RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q318)
          have q356 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q352 q349 q355
          have q357 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q318 (⟨4, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 60, 0⟩) rfl
          let q358 := RankCircuits.Cash.Proof.node q328 q354
          have q359 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q328 q354) (@RankCircuits.Cash.Proof.aj ℝ q5 q353 q358)
          let q360 := RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ q318
          have q361 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q353 q358) q360
          have q362 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q359 q357 q361
          have q363 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q325 q330) (RankCircuits.Cash.Proof.heqMul _ _ _ q348 q356) q362
          have q364 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl
          have q365 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q193 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
          let q366 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 150 RankCircuits.Cash.Proof.eps)
          have q367 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q366
          have q368 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q193 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
          let q369 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q366) 1 RankCircuits.Cash.Proof.eps
          let q370 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q369
          have q371 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q368 (@RankCircuits.Cash.Proof.azl ℝ q5 q370)
          have q372 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q201 q367 q117 q365 q371
          have q373 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q369 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q374 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q368 q373 q143
          have q375 := RankCircuits.Cash.L.negD _ _ 4 q374 (RankCircuits.Cash.L.packD _ _ q372)
          have q376 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q193) rfl
          have q377 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q369) rfl
          let q378 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q369
          have q379 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q376 q377 (@RankCircuits.Cash.Proof.aj ℝ q5 q194 q378)
          have q380 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q364 q379 q375
          have q381 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q194 q378) RankCircuits.Cash.Proof.Kind.eq q380
          have q382 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q193) rfl
          have q383 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q369) rfl
          let q384 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q193
          let q385 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q369
          have q386 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q382 q383 (@RankCircuits.Cash.Proof.aj ℝ q5 q384 q385)
          let q388 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q214) 1 RankCircuits.Cash.Proof.eps
          let q389 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q216) 1 RankCircuits.Cash.Proof.eps
          let q390 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q389
          let q391 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q205 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q388)) q390
          have q392 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q216
          have q393 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q214
          have q394 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q389 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          let q395 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q388
          have q396 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q206 (@RankCircuits.Cash.Proof.azl ℝ q5 q395)
          have q397 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q396 q394 (@RankCircuits.Cash.Proof.azr ℝ q5 q395)
          have q398 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q392 q203 q393 q111 (@RankCircuits.Cash.Proof.ajs ℝ q5 q390 q205) q397
          have q399 := @RankCircuits.Cash.L.weaken ℝ _ q214 1 3 rfl (RankCircuits.Cash.L.refute _ _ q236)
          have q400 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q389 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q401 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q388 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q402 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q256 q401 q143
          have q403 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q402 q400 q143
          have q405 := fun (q387 : RankCircuits.Cash.L.D q391 3) => RankCircuits.Cash.L.orClash _ _ _ _ q398 q399 (RankCircuits.Cash.L.negD _ _ _ q403 q387)
          have q406 := @RankCircuits.Cash.L.unpackD ℝ q5 q391 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q405)
          have q407 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q389) rfl
          have q408 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q195) rfl
          have q409 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q388) rfl
          have q410 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q408 q409 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
          let q411 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q388
          let q412 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q389
          have q413 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q195) q411) q412
          have q414 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q410 q407 q413
          have q415 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q381 q386) (RankCircuits.Cash.Proof.heqMul _ _ _ q406 q414) (@RankCircuits.Cash.Proof.right0 ℝ _ _ q412 _ _ _
            (@RankCircuits.Cash.Proof.both ℝ _ q384 q385 _ q411 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q384 _) (@RankCircuits.Cash.Proof.aj ℝ _ q385 q411) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q412))
          have q416 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 17856⟩) rfl
          have q417 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
          have q418 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl
          have q419 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨15625, 0, 0⟩) rfl
          have q420 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
          have q421 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q420 rfl
          have q422 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
          have q423 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q422 (@Eq.refl Bool true)
          have q424 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 248776, 0⟩)
            (⟨248776, 0, 0⟩) rfl
          have q425 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
          have q426 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q424 q425
          have q427 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q160 q417 q418 q419 q421 q423 q426 (@Eq.refl Bool true)
          have q428 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q166 rfl
          have q429 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
          have q430 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q429 (@Eq.refl Bool true)
          have q431 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
          have q432 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q430 q428 q431
          have q433 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q416 q432 (RankCircuits.Cash.L.packD _ _ q427)
          have q434 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q433
          have q435 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨175, 0, 0⟩) rfl
          have q436 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨175, 0, 0⟩) (⟨0, 6219400, 2550⟩) q166 rfl
          have q437 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨175, 0, 0⟩) (⟨175, 0, 0⟩) q429 rfl
          have q438 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨175, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 6219400, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
          have q439 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q437 q436 q438
          have q440 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q434 q435 q439
          let q442 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q220) 1 RankCircuits.Cash.Proof.eps
          let q443 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q205 q277) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q442)
          have q444 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q220
          have q445 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q276 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q446 := @RankCircuits.Cash.Proof.both ℝ _ q196 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q276) q205 q277 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q206 q445 q143
          let q447 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q442
          have q448 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q446 (@RankCircuits.Cash.Proof.azl ℝ q5 q447)
          have q449 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q272 q203 q444 q105 (@RankCircuits.Cash.Proof.ajs ℝ q5 q277 q205) q448
          have q450 := @RankCircuits.Cash.L.weaken ℝ _ q220 1 3 rfl (RankCircuits.Cash.L.refute _ _ q230)
          have q451 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q442 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q452 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q276 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q453 := @RankCircuits.Cash.Proof.both ℝ _ q205 q277 q196 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q276) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q256 q452 q143
          have q454 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q453 q451 q143
          have q456 := fun (q441 : RankCircuits.Cash.L.D q443 3) => RankCircuits.Cash.L.orClash _ _ _ _ q449 q450 (RankCircuits.Cash.L.negD _ _ _ q454 q441)
          have q457 := @RankCircuits.Cash.L.unpackD ℝ q5 q443 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q456)
          have q458 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q442) rfl
          have q459 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q195) rfl
          have q460 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q276) rfl
          let q461 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q195
          let q462 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q276
          have q463 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q459 q460 (@RankCircuits.Cash.Proof.aj ℝ q5 q461 q462)
          let q464 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q442
          have q465 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q461 q462) q464
          have q466 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q463 q458 q465
          have q467 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q440 (RankCircuits.Cash.Proof.heqMul _ _ _ q457 q466) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
            (@RankCircuits.Cash.Proof.right1 ℝ _ _ q464 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q464) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
          have q468 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q195 (⟨8, 0, 0⟩) (⟨32, 0, 0⟩) (⟨40, 0, 0⟩) rfl
          let q469 := RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ q195
          have q470 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q468 (@RankCircuits.Cash.Proof.aj ℝ q5 q469 q462)
          let q471 := RankCircuits.Cash.Proof.node q469 q462
          have q472 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q470 (@RankCircuits.Cash.Proof.aj ℝ q5 q384 q471)
          let q473 := RankCircuits.Cash.Proof.node q385 q411
          let q474 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨175, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q464
          let q475 := RankCircuits.Cash.Proof.node q384 q471
          let q476 := RankCircuits.Cash.Proof.node q473 q474
          have q477 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q472 (@RankCircuits.Cash.Proof.aj ℝ q5 q473 q474) (@RankCircuits.Cash.Proof.aj ℝ q5 q475 q476)
          have q478 := @RankCircuits.Cash.Proof.aj ℝ q5 q412 (RankCircuits.Cash.Proof.leaf ⟨0, 6219400, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
          have q479 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q475 q476) (RankCircuits.Cash.Proof.node q412 (RankCircuits.Cash.Proof.leaf ⟨0, 6219400, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
            (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
          have q480 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q477 q478 q479
          have q481 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q415 q467 q480
          have q482 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q195 (⟨0, 64, 0⟩) (⟨40, 0, 0⟩) (⟨0, 24, 0⟩) rfl
          let q483 := RankCircuits.Cash.Proof.leaf ⟨0, 24, 0⟩ q195
          have q484 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q482 (@RankCircuits.Cash.Proof.aj ℝ q5 q483 q462)
          let q485 := RankCircuits.Cash.Proof.node q483 q462
          have q486 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q484 (@RankCircuits.Cash.Proof.aj ℝ q5 q384 q485)
          let q487 := RankCircuits.Cash.Proof.node q384 q485
          let q488 := RankCircuits.Cash.Proof.node q358 q476
          have q489 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q486 (@RankCircuits.Cash.Proof.aj ℝ q5 q358 q476) (@RankCircuits.Cash.Proof.aj ℝ q5 q487 q488)
          let q490 := RankCircuits.Cash.Proof.node q412 q360
          have q491 := @RankCircuits.Cash.Proof.aj ℝ q5 q490 (RankCircuits.Cash.Proof.leaf ⟨0, 6219400, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
          have q492 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q360 q412) q491
          have q493 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q487 q488) (RankCircuits.Cash.Proof.node q490 (RankCircuits.Cash.Proof.leaf ⟨0, 6219400, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
            (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
          have q494 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q489 q492 q493
          have q495 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q363 q481 q494
          let q497 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 25 RankCircuits.Cash.Proof.eps)
          let q498 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q497) 1 RankCircuits.Cash.Proof.eps
          let q499 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q498
          let q500 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 24 RankCircuits.Cash.Proof.eps)
          let q501 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q500) 1 RankCircuits.Cash.Proof.eps
          let q502 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q501
          let q503 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q205 q499) q502
          have q504 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q500
          have q505 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q497
          have q506 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q501 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          let q507 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q498
          have q508 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q206 (@RankCircuits.Cash.Proof.azl ℝ q5 q507)
          have q509 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q508 q506 (@RankCircuits.Cash.Proof.azr ℝ q5 q507)
          have q510 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q504 q203 q505 q127 (@RankCircuits.Cash.Proof.ajs ℝ q5 q502 q205) q509
          have q515 := fun (q513 : RankCircuits.Cash.L.D q316 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q123 _ _ _ (RankCircuits.Cash.L.refute _ _ q80) (RankCircuits.Cash.L.refute _ _ q80) q513 rfl
          have q517 := fun (q512 : RankCircuits.Cash.L.D q500 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q125 _ _ _ (RankCircuits.Cash.L.refute _ _ q515) (RankCircuits.Cash.L.refute _ _ q515) q512 rfl
          have q519 := fun (q511 : RankCircuits.Cash.L.D q497 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q127 _ _ _ (RankCircuits.Cash.L.refute _ _ q517) (RankCircuits.Cash.L.refute _ _ q74) q511 rfl
          have q520 := @RankCircuits.Cash.L.weaken ℝ _ q497 1 3 rfl (RankCircuits.Cash.L.refute _ _ q519)
          have q521 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q498 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q522 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q256 q521 q143
          have q523 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q501 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          let q524 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q501
          have q525 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q205 q499) q502
            (RankCircuits.Cash.Proof.node q196 q507) q524 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q522 q523 q143
          have q527 := fun (q496 : RankCircuits.Cash.L.D q503 3) => RankCircuits.Cash.L.orClash _ _ _ _ q510 q520 (RankCircuits.Cash.L.negD _ _ _ q525 q496)
          have q528 := @RankCircuits.Cash.L.unpackD ℝ q5 q503 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q527)
          have q529 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q388 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
          have q530 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q388 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
          have q531 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q388) q204 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q388) RankCircuits.Cash.Proof.z q204 q530 (@RankCircuits.Cash.Proof.azl ℝ q5 q204)
          have q532 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q393 q200 q113 q529 q531
          have q533 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q198 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q534 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q530 q533 q143
          have q535 := RankCircuits.Cash.L.negD _ _ 4 q534 (RankCircuits.Cash.L.packD _ _ q532)
          have q536 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q388) rfl
          have q537 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q198) rfl
          have q538 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q536 q537 (@RankCircuits.Cash.Proof.aj ℝ _ q395 _)
          have q539 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q364 q538 q535
          have q540 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q395 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q198)) RankCircuits.Cash.Proof.Kind.eq q539
          have q541 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q388) rfl
          have q542 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q198) rfl
          have q543 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q541 q542 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
          have q544 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q28
          have q545 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q181 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
          have q546 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q181 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
          let q547 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q28) 1 RankCircuits.Cash.Proof.eps
          let q548 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q547
          have q549 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q546 (@RankCircuits.Cash.Proof.azl ℝ q5 q548)
          have q550 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q177 q544 q29 q545 q549
          have q551 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q547 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q552 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q546 q551 q143
          have q553 := RankCircuits.Cash.L.negD _ _ 4 q552 (RankCircuits.Cash.L.packD _ _ q550)
          have q554 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q181) rfl
          have q555 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q547) rfl
          let q556 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q547
          have q557 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q554 q555 (@RankCircuits.Cash.Proof.aj ℝ q5 q182 q556)
          have q558 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q364 q557 q553
          have q559 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q182 q556) RankCircuits.Cash.Proof.Kind.eq q558
          have q560 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q181) rfl
          have q561 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q547) rfl
          let q562 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q181
          let q563 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q547
          have q564 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q560 q561 (@RankCircuits.Cash.Proof.aj ℝ q5 q562 q563)
          have q565 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q540 q543) (RankCircuits.Cash.Proof.heqMul _ _ _ q559 q564) (@RankCircuits.Cash.Proof.right1 ℝ _ q562 q563 _ _ _
            (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q563 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q563) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q562 _))
          let q566 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q198) q563
          let q567 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q388
          let q568 := RankCircuits.Cash.Proof.node q499 q566
          have q569 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q499 q566) (@RankCircuits.Cash.Proof.aj ℝ q5 q567 q568)
          let q570 := RankCircuits.Cash.Proof.node q562 q205
          let q571 := RankCircuits.Cash.Proof.node q567 q568
          have q572 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q205 q562) q569 (@RankCircuits.Cash.Proof.aj ℝ q5 q570 q571)
          have q573 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q570 q571) q502
          have q574 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q572 q573
          have q575 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ q528 q565 q574
          have q576 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q21
          let q577 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q21) 1 RankCircuits.Cash.Proof.eps
          have q578 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q577 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
          have q579 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q577 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
          let q580 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q577
          let q581 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q577
          have q582 := @RankCircuits.Cash.Proof.left1 ℝ _ q9 q580 q581 RankCircuits.Cash.Proof.z q9 q579 (@RankCircuits.Cash.Proof.azr ℝ q5 q9)
          have q583 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q576 q15 q19 q578 q582
          have q584 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q583)
          let q586 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q37) 1 RankCircuits.Cash.Proof.eps
          let q587 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q586
          let q588 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q205 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q178)) q587
          have q589 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q37
          have q590 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q586 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          let q591 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q178
          have q592 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q206 (@RankCircuits.Cash.Proof.azl ℝ q5 q591)
          have q593 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q592 q590 (@RankCircuits.Cash.Proof.azr ℝ q5 q591)
          have q594 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q589 q203 q176 q35 (@RankCircuits.Cash.Proof.ajs ℝ q5 q587 q205) q593
          have q595 := @RankCircuits.Cash.L.weaken ℝ _ q34 1 3 rfl (RankCircuits.Cash.L.refute _ _ q90)
          have q596 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q586 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q597 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q178 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q598 := @RankCircuits.Cash.Proof.both ℝ _ q205 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q178) q196 q591 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q256 q597 q143
          have q599 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q598 q596 q143
          have q601 := fun (q585 : RankCircuits.Cash.L.D q588 3) => RankCircuits.Cash.L.orClash _ _ _ _ q594 q595 (RankCircuits.Cash.L.negD _ _ _ q599 q585)
          have q602 := @RankCircuits.Cash.L.unpackD ℝ q5 q588 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q601)
          have q603 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q586) rfl
          have q604 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q195) rfl
          have q605 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q178) rfl
          let q606 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q195
          let q607 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q178
          have q608 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q604 q605 (@RankCircuits.Cash.Proof.aj ℝ q5 q606 q607)
          let q609 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q586
          have q610 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q606 q607) q609
          have q611 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q608 q603 q610
          have q612 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q584 (RankCircuits.Cash.Proof.heqMul _ _ _ q602 q611) (@RankCircuits.Cash.Proof.both ℝ _ q9 q580 _ q609 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q606 q607 q9 _ _
            (@RankCircuits.Cash.Proof.aj ℝ _ q9 q607) (@RankCircuits.Cash.Proof.aj ℝ _ q606 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q580 q609) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
          let q614 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q40) 1 RankCircuits.Cash.Proof.eps
          let q615 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q43) 1 RankCircuits.Cash.Proof.eps
          let q616 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q615
          let q617 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q205 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q614)) q616
          have q618 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q43
          have q619 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q40
          have q620 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q615 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          let q621 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q614
          have q622 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q206 (@RankCircuits.Cash.Proof.azl ℝ q5 q621)
          have q623 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q622 q620 (@RankCircuits.Cash.Proof.azr ℝ q5 q621)
          have q624 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q618 q203 q619 q41 (@RankCircuits.Cash.Proof.ajs ℝ q5 q616 q205) q623
          have q625 := @RankCircuits.Cash.L.weaken ℝ _ q40 1 3 rfl (RankCircuits.Cash.L.refute _ _ q86)
          have q626 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q615 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q627 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q614 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q628 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q256 q627 q143
          have q629 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q628 q626 q143
          have q631 := fun (q613 : RankCircuits.Cash.L.D q617 3) => RankCircuits.Cash.L.orClash _ _ _ _ q624 q625 (RankCircuits.Cash.L.negD _ _ _ q629 q613)
          have q632 := @RankCircuits.Cash.L.unpackD ℝ q5 q617 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q631)
          have q633 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q615) rfl
          have q634 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q195) rfl
          have q635 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q614) rfl
          have q636 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q634 q635 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
          let q637 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q614
          let q638 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q615
          have q639 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q195) q637) q638
          have q640 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q636 q633 q639
          have q641 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q195 (⟨0, 16, 0⟩) (⟨0, 32, 0⟩) (⟨0, 48, 0⟩) rfl
          let q642 := RankCircuits.Cash.Proof.node q9 q607
          let q643 := RankCircuits.Cash.Proof.leaf ⟨0, 48, 0⟩ q195
          let q644 := RankCircuits.Cash.Proof.node q642 q637
          have q645 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q641 (@RankCircuits.Cash.Proof.aj ℝ q5 q642 q637) (@RankCircuits.Cash.Proof.aj ℝ q5 q643 q644)
          let q646 := RankCircuits.Cash.Proof.node q580 q609
          have q647 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q643 q644) (RankCircuits.Cash.Proof.node q638 q646)
          have q648 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q645 (@RankCircuits.Cash.Proof.ajs ℝ q5 q646 q638) q647
          have q649 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q612 (RankCircuits.Cash.Proof.heqMul _ _ _ q632 q640) q648
          have q650 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q195 (⟨1, 0, 0⟩) (⟨0, 48, 0⟩) (⟨0, 47, 0⟩) rfl
          let q651 := RankCircuits.Cash.Proof.leaf ⟨0, 47, 0⟩ q195
          have q652 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q650 (@RankCircuits.Cash.Proof.aj ℝ q5 q562 q651)
          let q653 := RankCircuits.Cash.Proof.node q568 q644
          have q654 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q568 q644) (@RankCircuits.Cash.Proof.aj ℝ q5 q567 q653)
          let q655 := RankCircuits.Cash.Proof.node q562 q651
          let q656 := RankCircuits.Cash.Proof.node q567 q653
          have q657 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q652 q654 (@RankCircuits.Cash.Proof.aj ℝ q5 q655 q656)
          let q658 := RankCircuits.Cash.Proof.node q638 q502
          have q659 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q502 q638) (@RankCircuits.Cash.Proof.aj ℝ q5 q658 q646)
          have q660 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q655 q656) (RankCircuits.Cash.Proof.node q658 q646)
          have q661 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q657 q659 q660
          have q662 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q575 q649 q661
          have q663 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q388 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
          have q664 := @RankCircuits.Cash.Proof.left1 ℝ _ q385 q411 q567 RankCircuits.Cash.Proof.z q385 q663 (@RankCircuits.Cash.Proof.azr ℝ q5 q385)
          let q665 := RankCircuits.Cash.Proof.node q385 q474
          have q666 := @RankCircuits.Cash.Proof.left0 ℝ _ q473 q474 q567 q385 q665 q664 (@RankCircuits.Cash.Proof.aj ℝ q5 q385 q474)
          have q667 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q666 (@RankCircuits.Cash.Proof.aj ℝ q5 q358 q665)
          let q668 := RankCircuits.Cash.Proof.node q358 q665
          have q669 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q667 (@RankCircuits.Cash.Proof.aj ℝ q5 q668 q653)
          have q670 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q195 (⟨0, 24, 0⟩) (⟨0, 47, 0⟩) (⟨0, 71, 0⟩) rfl
          let q671 := RankCircuits.Cash.Proof.leaf ⟨0, 71, 0⟩ q195
          have q672 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q670 (@RankCircuits.Cash.Proof.aj ℝ q5 q671 q462)
          let q673 := RankCircuits.Cash.Proof.node q562 q384
          let q674 := RankCircuits.Cash.Proof.node q671 q462
          have q675 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q384 q562) q672 (@RankCircuits.Cash.Proof.aj ℝ q5 q673 q674)
          let q676 := RankCircuits.Cash.Proof.node q673 q674
          let q677 := RankCircuits.Cash.Proof.node q668 q653
          have q678 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q675 q669 (@RankCircuits.Cash.Proof.aj ℝ q5 q676 q677)
          have q679 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 6219400, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q609
          let q680 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 6219400, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q609
          have q681 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q679 (@RankCircuits.Cash.Proof.aj ℝ q5 q580 q680)
          let q682 := RankCircuits.Cash.Proof.node q658 q490
          let q683 := RankCircuits.Cash.Proof.node q580 q680
          have q684 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q490 q658) q681 (@RankCircuits.Cash.Proof.aj ℝ q5 q682 q683)
          have q685 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q676 q677) (RankCircuits.Cash.Proof.node q682 q683)
          have q686 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q678 q684 q685
          have q687 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q495 q662 q686
          have q688 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q181 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
          have q689 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q193 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
          have q690 := @RankCircuits.Cash.Proof.both ℝ _ q188 q248 q562 q384 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q688 q689 q143
          have q691 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q195 (⟨179, 0, 0⟩) (⟨0, 71, 0⟩) (⟨108, 0, 0⟩) rfl
          have q692 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q276 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
          let q693 := RankCircuits.Cash.Proof.leaf ⟨108, 0, 0⟩ q195
          have q694 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q691 q692 (@RankCircuits.Cash.Proof.azr ℝ q5 q693)
          have q695 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q690 q694 (@RankCircuits.Cash.Proof.azl ℝ q5 q693)
          have q696 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 2550999999⟩ RankCircuits.Cash.Proof.eps) q693
          have q697 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q695 q696
          have q698 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q198 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
          have q699 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q198) q563 q251 RankCircuits.Cash.Proof.z q563 q698 (@RankCircuits.Cash.Proof.azl ℝ q5 q563)
          have q700 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q699 (@RankCircuits.Cash.Proof.aj ℝ q5 q499 q563)
          have q701 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q178 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
          have q702 := @RankCircuits.Cash.Proof.right1 ℝ _ q9 q607 q189 RankCircuits.Cash.Proof.z q9 q701 (@RankCircuits.Cash.Proof.azr ℝ q5 q9)
          let q703 := RankCircuits.Cash.Proof.node q9 q637
          have q704 := @RankCircuits.Cash.Proof.right0 ℝ _ q642 q637 q189 q9 q703 q702 (@RankCircuits.Cash.Proof.aj ℝ q5 q9 q637)
          let q705 := RankCircuits.Cash.Proof.node q499 q563
          have q706 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q700 q704 (@RankCircuits.Cash.Proof.aj ℝ q5 q705 q703)
          have q707 := @RankCircuits.Cash.Proof.aj ℝ q5 q668 (RankCircuits.Cash.Proof.node q705 q703)
          have q708 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q706 q707
          have q709 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q697 q708 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
          have q710 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
            (⟨0, 616758895028100, 2550⟩) (⟨0, 6219400, 2550⟩) (⟨0, 616758901247500, 2550⟩) rfl
          have q711 := @RankCircuits.Cash.Proof.aj ℝ q5 q310 (RankCircuits.Cash.Proof.leaf ⟨0, 616758901247500, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
          have q712 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q710 q711
          let q713 := RankCircuits.Cash.Proof.node q310 (RankCircuits.Cash.Proof.leaf ⟨0, 616758901247500, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
          have q714 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q712 (@RankCircuits.Cash.Proof.aj ℝ q5 q713 q609)
          let q715 := RankCircuits.Cash.Proof.node q580 q296
          let q716 := RankCircuits.Cash.Proof.node q713 q609
          have q717 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q296 q580) q714 (@RankCircuits.Cash.Proof.aj ℝ q5 q715 q716)
          have q718 := @RankCircuits.Cash.Proof.aj ℝ q5 q682 (RankCircuits.Cash.Proof.node q715 q716)
          have q719 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q717 q718
          have q720 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q709 q719 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
          have q721 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q314 q687 q720
          have q722 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q332 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
          have q723 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q332 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
          have q724 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q332) q616 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q332) RankCircuits.Cash.Proof.z q616 q723 (@RankCircuits.Cash.Proof.azl ℝ q5 q616)
          have q725 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q335 q618 q44 q722 q724
          have q726 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q723 q626 q143
          have q727 := RankCircuits.Cash.L.negD _ _ 4 q726 (RankCircuits.Cash.L.packD _ _ q725)
          have q728 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q332) rfl
          have q729 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q615) rfl
          have q730 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q728 q729 (@RankCircuits.Cash.Proof.aj ℝ _ q337 _)
          have q731 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q364 q730 q727
          have q732 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q337 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q615)) RankCircuits.Cash.Proof.Kind.eq q731
          have q733 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q332) rfl
          have q734 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q615) rfl
          have q735 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q733 q734 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
          have q736 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q218
          have q737 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q442 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
          have q738 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q442 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
          let q739 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q218) 1 RankCircuits.Cash.Proof.eps
          let q740 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q739
          have q741 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q738 (@RankCircuits.Cash.Proof.azl ℝ q5 q740)
          have q742 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q444 q736 q107 q737 q741
          have q743 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q739 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q744 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q738 q743 q143
          have q745 := RankCircuits.Cash.L.negD _ _ 4 q744 (RankCircuits.Cash.L.packD _ _ q742)
          have q746 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q442) rfl
          have q747 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q739) rfl
          have q748 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q746 q747 (@RankCircuits.Cash.Proof.aj ℝ _ q447 _)
          have q749 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q364 q748 q745
          have q750 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q447 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q739)) RankCircuits.Cash.Proof.Kind.eq q749
          have q751 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q442) rfl
          have q752 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨32, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q739) rfl
          have q753 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q751 q752 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
          have q754 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q732 q735) (RankCircuits.Cash.Proof.heqMul _ _ _ q750 q753) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
            (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
          have q755 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q321 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
          have q756 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q321 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
          let q757 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q321
          have q758 := @RankCircuits.Cash.Proof.left0 ℝ _ q328 q502 q757 RankCircuits.Cash.Proof.z q502 q756 (@RankCircuits.Cash.Proof.azl ℝ q5 q502)
          have q759 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q317 q504 q125 q755 q758
          have q760 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q756 q523 q143
          have q761 := RankCircuits.Cash.L.negD _ _ 4 q760 (RankCircuits.Cash.L.packD _ _ q759)
          have q762 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q321) rfl
          have q763 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q501) rfl
          let q764 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q501
          have q765 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q762 q763 (@RankCircuits.Cash.Proof.aj ℝ q5 q322 q764)
          have q766 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q364 q765 q761
          have q767 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q322 q764) RankCircuits.Cash.Proof.Kind.eq q766
          have q768 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q321) rfl
          have q769 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q501) rfl
          have q770 := @RankCircuits.Cash.Proof.mulL ℝ _ q322 q764 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q757 q524 (RankCircuits.Cash.Proof.node q757 q524) q768 q769
            (@RankCircuits.Cash.Proof.aj ℝ q5 q757 q524)
          have q771 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q754 (RankCircuits.Cash.Proof.heqMul _ _ _ q767 q770) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q757 q524 _ _ _
            (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q757 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q757) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q524) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
          have q772 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q739 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
          have q773 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q739 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
          have q774 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q739) q390 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q739) RankCircuits.Cash.Proof.z q390 q773 (@RankCircuits.Cash.Proof.azl ℝ q5 q390)
          have q775 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q736 q392 q109 q772 q774
          have q776 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q773 q400 q143
          have q777 := RankCircuits.Cash.L.negD _ _ 4 q776 (RankCircuits.Cash.L.packD _ _ q775)
          have q778 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q739) rfl
          have q779 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q389) rfl
          have q780 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q778 q779 (@RankCircuits.Cash.Proof.aj ℝ _ q740 _)
          have q781 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q364 q780 q777
          have q782 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q740 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q389)) RankCircuits.Cash.Proof.Kind.eq q781
          have q783 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q739) rfl
          have q784 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨16, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q389) rfl
          have q785 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q783 q784 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
          let q787 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q52) 1 RankCircuits.Cash.Proof.eps
          let q788 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q287
          let q789 := RankCircuits.Cash.Proof.node q205 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q787) q788)
          have q790 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q52
          have q791 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q287 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          let q792 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q787
          have q793 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q791 (@RankCircuits.Cash.Proof.azr ℝ q5 q792)
          have q794 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q206 q793 (@RankCircuits.Cash.Proof.azl ℝ q5 q792)
          have q795 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q286 q203 q790 q53 (@RankCircuits.Cash.Proof.ajs ℝ q5 q788 q205) q794
          have q796 := @RankCircuits.Cash.L.weaken ℝ _ q52 1 3 rfl (RankCircuits.Cash.L.refute _ _ q78)
          have q797 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q787 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q798 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q287 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q799 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q797 q798 q143
          have q800 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q256 q799 q143
          have q802 := fun (q786 : RankCircuits.Cash.L.D q789 3) => RankCircuits.Cash.L.orClash _ _ _ _ q795 q796 (RankCircuits.Cash.L.negD _ _ _ q800 q786)
          have q803 := @RankCircuits.Cash.L.unpackD ℝ q5 q789 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q802)
          have q804 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 120, 0⟩) (⟨0, 120, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q195) rfl
          have q805 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 120, 0⟩) (⟨120, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q787) rfl
          have q806 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 120, 0⟩) (⟨0, 120, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q287) rfl
          have q807 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q805 q806 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
          let q808 := RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ q195
          let q809 := RankCircuits.Cash.Proof.leaf ⟨120, 0, 0⟩ q787
          let q810 := RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ q287
          have q811 := @RankCircuits.Cash.Proof.aj ℝ q5 q808 (RankCircuits.Cash.Proof.node q809 q810)
          have q812 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q804 q807 q811
          let q813 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q389
          let q814 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q739
          let q815 := RankCircuits.Cash.Proof.node q813 q809
          have q816 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q813 q809) (@RankCircuits.Cash.Proof.aj ℝ q5 q814 q815)
          let q817 := RankCircuits.Cash.Proof.node q814 q815
          have q818 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q816 (@RankCircuits.Cash.Proof.aj ℝ q5 q817 q810)
          have q819 := @RankCircuits.Cash.Proof.aj ℝ q5 q808 (RankCircuits.Cash.Proof.node q817 q810)
          have q820 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q818 q819
          have q821 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q782 q785) (RankCircuits.Cash.Proof.heqMul _ _ _ q803 q812) q820
          have q822 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q787 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
          have q823 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q787 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
          have q824 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q787) q333 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q787) RankCircuits.Cash.Proof.z q333 q823 (@RankCircuits.Cash.Proof.azl ℝ q5 q333)
          have q825 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q790 q315 q50 q822 q824
          have q826 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q823 q342 q143
          have q827 := RankCircuits.Cash.L.negD _ _ 4 q826 (RankCircuits.Cash.L.packD _ _ q825)
          have q828 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q787) rfl
          have q829 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q318) rfl
          have q830 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q828 q829 (@RankCircuits.Cash.Proof.aj ℝ _ q792 _)
          have q831 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q364 q830 q827
          have q832 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q792 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q318)) RankCircuits.Cash.Proof.Kind.eq q831
          have q833 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 120, 0⟩) (⟨0, 120, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q787) rfl
          have q834 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 120, 0⟩) (⟨60, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q318) rfl
          have q835 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q833 q834 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
          have q836 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q787 (⟨120, 0, 0⟩) (⟨0, 120, 0⟩) rfl
          have q837 := @RankCircuits.Cash.Proof.left1 ℝ _ q813 q809 (RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ q787) RankCircuits.Cash.Proof.z q813 q836 (@RankCircuits.Cash.Proof.azr ℝ q5 q813)
          let q838 := RankCircuits.Cash.Proof.leaf ⟨60, 0, 0⟩ q318
          have q839 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q837 (@RankCircuits.Cash.Proof.aj ℝ q5 q813 q838)
          let q840 := RankCircuits.Cash.Proof.node q813 q838
          have q841 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q839 (@RankCircuits.Cash.Proof.aj ℝ q5 q814 q840)
          let q842 := RankCircuits.Cash.Proof.node q814 q840
          have q843 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q841 (@RankCircuits.Cash.Proof.aj ℝ q5 q842 q810)
          have q844 := @RankCircuits.Cash.Proof.aj ℝ q5 q808 (RankCircuits.Cash.Proof.node q842 q810)
          have q845 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q843 q844
          have q846 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q821 (RankCircuits.Cash.Proof.heqMul _ _ _ q832 q835) q845
          have q847 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q739 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
          let q848 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q615
          have q849 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q847 (@RankCircuits.Cash.Proof.azr ℝ q5 q848)
          have q850 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q849 (@RankCircuits.Cash.Proof.aj ℝ q5 q848 q524)
          let q851 := RankCircuits.Cash.Proof.node q848 q524
          have q852 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q850 (@RankCircuits.Cash.Proof.aj ℝ q5 q851 q840)
          let q853 := RankCircuits.Cash.Proof.node q851 q840
          have q854 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q852 (@RankCircuits.Cash.Proof.aj ℝ q5 q853 q810)
          let q855 := RankCircuits.Cash.Proof.node q757 (RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q332)
          let q856 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q442
          let q857 := RankCircuits.Cash.Proof.node q855 q856
          have q858 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q808 q857) (RankCircuits.Cash.Proof.node q853 q810)
          have q859 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q857 q808) q854 q858
          have q860 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q771 q846 q859
          let q862 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q25) 1 RankCircuits.Cash.Proof.eps
          let q863 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q205 q548) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q862)
          have q864 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q25
          have q865 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q547 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q866 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q206 q865 q143
          let q867 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q862
          have q868 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q866 (@RankCircuits.Cash.Proof.azl ℝ q5 q867)
          have q869 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q544 q203 q864 q26 (@RankCircuits.Cash.Proof.ajs ℝ q5 q548 q205) q868
          have q870 := @RankCircuits.Cash.L.weaken ℝ _ q25 1 3 rfl (RankCircuits.Cash.L.refute _ _ q96)
          have q872 := fun (q861 : RankCircuits.Cash.L.D q863 3) => RankCircuits.Cash.L.orClash _ _ _ _ q869 q870 (@RankCircuits.Cash.L.negD ℝ _ q863 _ 3 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q867 _ _ _
            (@RankCircuits.Cash.Proof.both ℝ _ q205 q548 q196 _ _ _ _ q256 q551 q143) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q862 _ _ (@Eq.refl Bool true)) q143) q861)
          have q873 := @RankCircuits.Cash.L.unpackD ℝ q5 q863 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q872)
          have q874 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q862) rfl
          have q875 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q195) rfl
          have q876 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q547) rfl
          have q877 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q875 q876 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
          let q878 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q195
          let q879 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q547
          have q880 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q878 q879) (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q862)
          have q881 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q877 q874 q880
          let q883 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 300 RankCircuits.Cash.Proof.eps)
          let q884 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q883) 1 RankCircuits.Cash.Proof.eps
          let q885 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q884
          let q886 := RankCircuits.Cash.Proof.node q507 (RankCircuits.Cash.Proof.node q13 q885)
          have q887 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q883
          have q888 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q884 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
          have q889 := @RankCircuits.Cash.Proof.left1 ℝ _ q150 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q884) q885 RankCircuits.Cash.Proof.z q150 q888 (@RankCircuits.Cash.Proof.azr ℝ q5 q150)
          have q890 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q521 q889 (@RankCircuits.Cash.Proof.azl ℝ q5 q150)
          have q891 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q887 q505 q14 q129 (@RankCircuits.Cash.Proof.ajs ℝ q5 q885 q507) q890
          have q896 := fun (q894 : RankCircuits.Cash.L.D q366 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q117 _ _ _ (RankCircuits.Cash.L.refute _ _ q240) (RankCircuits.Cash.L.refute _ _ q240) q894 rfl
          have q898 := fun (q893 : RankCircuits.Cash.L.D q883 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q120 _ _ _ (RankCircuits.Cash.L.refute _ _ q896) (RankCircuits.Cash.L.refute _ _ q896) q893 rfl
          have q900 := fun (q892 : RankCircuits.Cash.L.D q11 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q129 _ _ _ (RankCircuits.Cash.L.refute _ _ q898) (RankCircuits.Cash.L.refute _ _ q519) q892 rfl
          have q901 := @RankCircuits.Cash.L.weaken ℝ _ q11 1 3 rfl (RankCircuits.Cash.L.refute _ _ q900)
          have q902 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q498 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q903 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q884 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q904 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q153 q903 q143
          have q905 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q902 q904 q143
          have q907 := fun (q882 : RankCircuits.Cash.L.D q886 3) => RankCircuits.Cash.L.orClash _ _ _ _ q891 q901 (RankCircuits.Cash.L.negD _ _ _ q905 q882)
          have q908 := @RankCircuits.Cash.L.unpackD ℝ q5 q886 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q907)
          have q909 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q862 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
          have q910 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q862 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
          have q911 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q577)
          have q912 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q910 q911
          have q913 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q864 q576 q23 q909 q912
          have q914 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q577 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q915 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q862) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q577) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q862) (RankCircuits.Cash.Proof.leaf
            ⟨0, 1, 0⟩ q577) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q910 q914 q143
          have q916 := RankCircuits.Cash.L.negD _ _ 4 q915 (RankCircuits.Cash.L.packD _ _ q913)
          have q917 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q862) rfl
          have q918 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q577) (@Eq.refl Bool true)
          let q919 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q577
          have q920 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q917 q918 (@RankCircuits.Cash.Proof.aj ℝ q5 q867 q919)
          have q921 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q364 q920 q916
          have q922 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q867 q919) RankCircuits.Cash.Proof.Kind.eq q921
          have q923 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q862) rfl
          have q924 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q577) rfl
          let q925 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q862
          have q926 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q923 q924 (@RankCircuits.Cash.Proof.aj ℝ q5 q925 q581)
          let q927 := RankCircuits.Cash.Proof.node q13 q581
          have q928 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q13 q581) (@RankCircuits.Cash.Proof.aj ℝ q5 q925 q927)
          let q929 := RankCircuits.Cash.Proof.node q925 q927
          have q930 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q928 (@RankCircuits.Cash.Proof.aj ℝ q5 q929 q885)
          have q931 := @RankCircuits.Cash.Proof.aj ℝ q5 q507 (RankCircuits.Cash.Proof.node q929 q885)
          have q932 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q930 q931
          have q933 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q908 (RankCircuits.Cash.Proof.heqMul _ _ _ q922 q926) q932
          let q934 := RankCircuits.Cash.Proof.node q507 q879
          have q935 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q879 q507) (@RankCircuits.Cash.Proof.aj ℝ q5 q878 q934)
          have q936 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q862 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
          have q937 := @RankCircuits.Cash.Proof.right0 ℝ _ q925 q927 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q862) RankCircuits.Cash.Proof.z q927 q936 (@RankCircuits.Cash.Proof.azl ℝ q5 q927)
          have q938 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q937 (@RankCircuits.Cash.Proof.aj ℝ q5 q927 q885)
          have q939 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q878 q934) (RankCircuits.Cash.Proof.node q927 q885)
          have q940 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q935 q938 q939
          have q941 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q873 q881) q933 q940
          have q942 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q195 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
          have q943 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q195 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
          have q944 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q195) q788 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q195) RankCircuits.Cash.Proof.z q788 q943 (@RankCircuits.Cash.Proof.azl ℝ q5 q788)
          have q945 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q203 q286 q56 q942 q944
          have q946 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q943 q798 q143
          have q947 := RankCircuits.Cash.L.negD _ _ 4 q946 (RankCircuits.Cash.L.packD _ _ q945)
          have q948 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q195) rfl
          have q949 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q287) rfl
          have q950 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q948 q949 (@RankCircuits.Cash.Proof.aj ℝ _ q205 _)
          have q951 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q364 q950 q947
          have q952 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q205 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q287)) RankCircuits.Cash.Proof.Kind.eq q951
          have q953 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q195) rfl
          have q954 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨16, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q287) rfl
          have q955 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q953 q954 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
          have q956 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q195 (⟨0, 4, 0⟩) (⟨16, 0, 0⟩) (⟨12, 0, 0⟩) rfl
          let q957 := RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ q195
          have q958 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q956 (@RankCircuits.Cash.Proof.aj ℝ q5 q957 q934)
          let q959 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q287
          let q960 := RankCircuits.Cash.Proof.node q927 q959
          have q961 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q927 q959) (@RankCircuits.Cash.Proof.aj ℝ q5 q960 q885)
          have q962 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q957 q934) (RankCircuits.Cash.Proof.node q960 q885)
          have q963 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q958 q961 q962
          have q964 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q941 (RankCircuits.Cash.Proof.heqMul _ _ _ q952 q955) q963
          have q966 := @RankCircuits.Cash.L.linkOne ℝ q5 RankCircuits.Cash.L.Rules.realLaw
          have q967 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl
          have q968 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q17 rfl
          have q969 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
            (⟨6, 0, 0⟩) rfl
          have q970 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl
          have q971 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q17 rfl
          have q972 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
            (⟨3, 0, 0⟩) rfl
          have q973 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q17 rfl
          have q974 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
            (⟨2, 0, 0⟩) rfl
          have q975 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q160 q160 q418 q418 q973 q974
          have q976 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q975 q160 q970 q418 q971 q972
          have q977 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q976 q976 q967 q967 q968 q969
          have q978 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨64, 0, 0⟩) rfl
          have q979 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q17 rfl
          have q980 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q977 q417 q978 q419 q979 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
          have q981 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999⟩) rfl
          have q982 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1000000, 0, 0⟩) rfl
          have q983 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
          have q984 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
          have q985 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩)
            (⟨1, 0, 0⟩) rfl
          have q986 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q985 q984 q143
          have q987 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q966 q980 q981 q982 q983 q986
          have q988 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q17 rfl
          have q989 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
          have q990 := RankCircuits.Cash.L.posScaleD _ _ _ _ q981 q988 q989
          have q991 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
          have q992 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q17 rfl
          have q993 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 1000000) q992
          have q994 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q993 q988
          have q995 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 1000000) q994
          have q996 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q995 q66 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
          have q997 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q996 (And.right (ssmall e))
          have q998 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q64) rfl
          have q999 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q983 q998 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
          have q1000 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q982 q999 (RankCircuits.Cash.L.packD _ _ q997)
          have q1001 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
          have q1002 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q64 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
          have q1003 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1001 q1002 q143
          have q1004 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q17 rfl
          have q1005 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q64) rfl
          have q1006 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1004 q1005 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
          have q1007 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q981 q1006 (RankCircuits.Cash.L.negD _ _ _ q1003 q1000)
          have q1008 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q257
          have q1009 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
          have q1010 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q64)
          have q1011 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1009 q1010
          have q1012 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
            (⟨0, 1, 0⟩) rfl
          have q1013 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨6, 0, 0⟩)
            (⟨0, 6, 0⟩) rfl
          have q1014 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1013 (@RankCircuits.Cash.Proof.azr ℝ q5 q266)
          have q1015 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1012 q1014 (@RankCircuits.Cash.Proof.azl ℝ q5 q266)
          have q1017 := fun (q965 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q266 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
            (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q1008 q987 q1011 q1015 1 _ _ _
            (RankCircuits.Cash.L.packD _ _ q70) q990 q1007 q965 (@Eq.refl Bool true)
          have q1018 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1012 (@RankCircuits.Cash.Proof.both ℝ _ q266 _ q260 _ _ _ _ q259 q1013 q143) q143
          have q1019 := RankCircuits.Cash.L.negD _ _ _ q1018 (RankCircuits.Cash.L.refute _ _ q1017)
          have q1020 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q260 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
            (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) RankCircuits.Cash.Proof.Kind.ge q1019
          have q1021 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨175, 0, 0⟩) (⟨0, 175, 0⟩) q429 rfl
          have q1022 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨175, 0, 0⟩) (⟨0, 175, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q258) rfl
          have q1023 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨175, 0, 0⟩) (⟨0, 1050, 0⟩) q166 rfl
          have q1024 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1022 q1023 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
          let q1025 := RankCircuits.Cash.Proof.leaf ⟨0, 175, 0⟩ q258
          have q1026 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 175, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q1025 (RankCircuits.Cash.Proof.leaf ⟨0, 1050, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
            (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
          have q1027 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1021 q1024 q1026
          have q1028 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1020 q435 q1027
          have q1029 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
          have q1030 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
          have q1031 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
          have q1032 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1030 q1031
          have q1033 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q160 q1032)
          have q1034 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
            (⟨0, 1, 0⟩) rfl
          have q1035 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1030 q1034 q143
          have q1036 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q17 rfl
          have q1037 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q166 rfl
          have q1038 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1036 q1037 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
          have q1039 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q1029 q1038 (RankCircuits.Cash.L.negD _ _ 1 q1035 q1033)
          have q1040 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
            (⟨50000000, 0, 34657358⟩) rfl
          have q1041 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1001 q1040 q143
          have q1042 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre
            (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q1041 q1039)
          have q1043 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨427504694996232486039, 0, 2550999999⟩) (⟨0, 427504694996232486039, 2550999999⟩) q17 rfl
          have q1044 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨427504694996232486039, 0, 2550999999⟩) (⟨616758903926050, 0, 2550⟩) q166 rfl
          have q1045 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1043 q1044 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
          have q1046 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1042 q171 q1045
          have q1047 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 175, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 2550999999⟩ RankCircuits.Cash.Proof.eps)
          have q1048 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1050, 0⟩)
            (⟨616758903926050, 0, 2550⟩) (⟨616758901247500, 0, 2550⟩) rfl
          have q1049 := @RankCircuits.Cash.Proof.aj ℝ q5 q1025 (RankCircuits.Cash.Proof.leaf ⟨616758901247500, 0, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
          have q1050 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1048 q1049
          let q1051 := RankCircuits.Cash.Proof.node q1025 (RankCircuits.Cash.Proof.leaf ⟨616758901247500, 0, 2550⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
          have q1052 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 2550999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 175, 0⟩
            (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q1051
          have q1053 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1047 q1050 q1052
          have q1054 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q1028 q1046 q1053
          have q1055 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q369 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
          have q1056 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q369 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
          let q1057 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q369
          have q1058 := @RankCircuits.Cash.Proof.left0 ℝ _ q385 q885 q1057 RankCircuits.Cash.Proof.z q885 q1056 (@RankCircuits.Cash.Proof.azl ℝ q5 q885)
          have q1059 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q367 q887 q120 q1055 q1058
          have q1060 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1056 q903 q143
          have q1061 := RankCircuits.Cash.L.negD _ _ 4 q1060 (RankCircuits.Cash.L.packD _ _ q1059)
          have q1062 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q369) rfl
          have q1063 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q884) rfl
          have q1064 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1062 q1063 (@RankCircuits.Cash.Proof.aj ℝ _ q370 _)
          have q1065 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q364 q1064 q1061
          have q1066 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q370 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q884)) RankCircuits.Cash.Proof.Kind.eq q1065
          have q1067 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q369) rfl
          have q1068 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q884) rfl
          have q1069 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1067 q1068 (@RankCircuits.Cash.Proof.aj ℝ _ q1057 _)
          have q1070 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q614 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
          have q1071 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q614 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
          have q1072 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q614) q587 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q614) RankCircuits.Cash.Proof.z q587 q1071 (@RankCircuits.Cash.Proof.azl ℝ q5 q587)
          have q1073 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q619 q589 q38 q1070 q1072
          have q1074 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1071 q596 q143
          have q1075 := RankCircuits.Cash.L.negD _ _ 4 q1074 (RankCircuits.Cash.L.packD _ _ q1073)
          have q1076 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q614) rfl
          have q1077 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q586) rfl
          have q1078 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1076 q1077 (@RankCircuits.Cash.Proof.aj ℝ _ q621 _)
          have q1079 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q364 q1078 q1075
          have q1080 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q621 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q586)) RankCircuits.Cash.Proof.Kind.eq q1079
          have q1081 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q614) rfl
          have q1082 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q586) rfl
          have q1083 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1081 q1082 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
          have q1084 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1066 q1069) (RankCircuits.Cash.Proof.heqMul _ _ _ q1080 q1083) (@RankCircuits.Cash.Proof.both ℝ _ q1057 _ _ _ _ _ _
            (@RankCircuits.Cash.Proof.aj ℝ _ q1057 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
          have q1085 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 175, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1057
          let q1086 := RankCircuits.Cash.Proof.node q1057 (RankCircuits.Cash.Proof.leaf ⟨0, 175, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
          let q1087 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q614
          have q1088 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1085 (@RankCircuits.Cash.Proof.aj ℝ q5 q1086 q1087)
          let q1089 := RankCircuits.Cash.Proof.node q1086 q1087
          have q1090 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 2550999999⟩ RankCircuits.Cash.Proof.eps) q1089
          have q1091 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1088 q1090
          let q1092 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q586
          let q1093 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q884) q1092
          have q1094 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 2550999999⟩ RankCircuits.Cash.Proof.eps) q1089) (RankCircuits.Cash.Proof.node q1051 q1093)
          have q1095 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1091 (@RankCircuits.Cash.Proof.aj ℝ q5 q1051 q1093) q1094
          have q1096 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q1054 q1084 q1095
          have q1097 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q884) q1092 q885 RankCircuits.Cash.Proof.z q1092 q903 (@RankCircuits.Cash.Proof.azl ℝ q5 q1092)
          have q1098 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1097 (@RankCircuits.Cash.Proof.aj ℝ q5 q1051 q1092)
          let q1099 := RankCircuits.Cash.Proof.node q1051 q1092
          have q1100 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1098 (@RankCircuits.Cash.Proof.aj ℝ q5 q960 q1099)
          have q1101 := @RankCircuits.Cash.Proof.ajs ℝ q5 q957 (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 2550999999⟩ RankCircuits.Cash.Proof.eps)
          let q1102 := RankCircuits.Cash.Proof.node q934 q1087
          have q1103 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q934 q1087) (@RankCircuits.Cash.Proof.aj ℝ q5 q1086 q1102)
          let q1104 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 2550999999⟩ RankCircuits.Cash.Proof.eps) q957
          let q1105 := RankCircuits.Cash.Proof.node q1086 q1102
          have q1106 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1101 q1103 (@RankCircuits.Cash.Proof.aj ℝ q5 q1104 q1105)
          have q1107 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1104 q1105) (RankCircuits.Cash.Proof.node q960 q1099)
          have q1108 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1106 q1100 q1107
          have q1109 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q964 q1096 q1108
          have q1110 := @RankCircuits.Cash.Proof.ajs ℝ q5 q856 (RankCircuits.Cash.Proof.leaf ⟨0, 175, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
          let q1111 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 175, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q856
          have q1112 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1110 (@RankCircuits.Cash.Proof.aj ℝ q5 q1057 q1111)
          let q1113 := RankCircuits.Cash.Proof.node q1057 q1111
          have q1114 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1112 (@RankCircuits.Cash.Proof.aj ℝ q5 q855 q1113)
          let q1115 := RankCircuits.Cash.Proof.node q855 q1113
          have q1116 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1114 (@RankCircuits.Cash.Proof.aj ℝ q5 q1115 q1102)
          have q1117 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q195 (⟨0, 120, 0⟩) (⟨12, 0, 0⟩) (⟨0, 108, 0⟩) rfl
          let q1118 := RankCircuits.Cash.Proof.leaf ⟨0, 108, 0⟩ q195
          have q1119 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 2550999999⟩ RankCircuits.Cash.Proof.eps) q1118
          have q1120 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1117 q1119
          have q1121 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 2550999999⟩ RankCircuits.Cash.Proof.eps) q1118) (RankCircuits.Cash.Proof.node q1115 q1102)
          have q1122 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1120 q1116 q1121
          have q1123 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q287 (⟨0, 120, 0⟩) (⟨0, 8, 0⟩) (⟨0, 128, 0⟩) rfl
          let q1124 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q287
          have q1125 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1123 (@RankCircuits.Cash.Proof.aj ℝ q5 q927 q1124)
          let q1126 := RankCircuits.Cash.Proof.node q927 q1124
          have q1127 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1125 (@RankCircuits.Cash.Proof.aj ℝ q5 q1126 q1099)
          have q1128 := @RankCircuits.Cash.Proof.aj ℝ q5 q853 (RankCircuits.Cash.Proof.node q1126 q1099)
          have q1129 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1127 q1128
          have q1130 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1122 q1129 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
          have q1131 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q860 q1109 q1130
          have q1132 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨427504694996232486039, 0, 2550999999⟩) (⟨0, 427504694996232486039, 2550999999⟩) rfl
          have q1133 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q195 (⟨108, 0, 0⟩) (⟨0, 108, 0⟩) rfl
          have q1134 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1132 q1133 q143
          have q1135 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q442 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
          have q1136 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨175, 0, 0⟩)
            (⟨0, 175, 0⟩) rfl
          have q1137 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1136 q1135 q143
          have q1138 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1056 q1137 q143
          have q1139 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q332 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
          have q1140 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q756 q1139 q143
          have q1141 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1140 q1138 q143
          have q1142 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q547 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
          have q1143 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q521 q1142 q143
          have q1144 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q614 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
          have q1145 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1144 (@RankCircuits.Cash.Proof.azr ℝ q5 q9)
          have q1146 := @RankCircuits.Cash.Proof.both ℝ _ q705 q703 q934 q1087 RankCircuits.Cash.Proof.z q9 q9 q1143 q1145 (@RankCircuits.Cash.Proof.azl ℝ q5 q9)
          have q1147 := @RankCircuits.Cash.Proof.both ℝ _ q668 (RankCircuits.Cash.Proof.node q705 q703) q1115 q1102 RankCircuits.Cash.Proof.z q9 q9 q1141 q1146 (@RankCircuits.Cash.Proof.azl ℝ q5 q9)
          have q1148 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 2550999999⟩ RankCircuits.Cash.Proof.eps) q693) (RankCircuits.Cash.Proof.node q668
            (RankCircuits.Cash.Proof.node q705 q703)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 2550999999⟩ RankCircuits.Cash.Proof.eps) q1118)
            (RankCircuits.Cash.Proof.node q1115 q1102) RankCircuits.Cash.Proof.z q9 q9 q1134 q1147 (@RankCircuits.Cash.Proof.azl ℝ q5 q9)
          have q1149 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q615 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
          have q1150 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1149 q523 q143
          have q1151 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q389 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
          have q1152 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q318 (⟨0, 60, 0⟩) (⟨60, 0, 0⟩) rfl
          have q1153 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1151 q1152 q143
          have q1154 := @RankCircuits.Cash.Proof.both ℝ _ q658 q490 q851 q840 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1150 q1153 q143
          have q1155 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q579 (@RankCircuits.Cash.Proof.azr ℝ q5 q13)
          have q1156 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q287 (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
          have q1157 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1155 q1156 (@RankCircuits.Cash.Proof.azr ℝ q5 q13)
          have q1158 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q586 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
          have q1159 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q258 (⟨175, 0, 0⟩) (⟨0, 175, 0⟩) rfl
          have q1160 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
            (⟨0, 616758901247500, 2550⟩) (⟨616758901247500, 0, 2550⟩) rfl
          have q1161 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1159 q1160 q143
          have q1162 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1161 q1158 q143
          have q1163 := @RankCircuits.Cash.Proof.both ℝ _ q715 q716 q1126 q1099 q13 RankCircuits.Cash.Proof.z q13 q1157 q1162 (@RankCircuits.Cash.Proof.azr ℝ q5 q13)
          have q1164 := @RankCircuits.Cash.Proof.both ℝ _ q682 (RankCircuits.Cash.Proof.node q715 q716) q853 (RankCircuits.Cash.Proof.node q1126 q1099) RankCircuits.Cash.Proof.z q13 q13 q1154 q1163 (@RankCircuits.Cash.Proof.azl ℝ q5 q13)
          have q1165 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1148 q1164 (@RankCircuits.Cash.Proof.aj ℝ q5 q9 q13)
          have q1166 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q721 q1131 q1165
          have q1168 := fun (q1 : ¬q3 ^ 300 * q3 ^ 25 ≤ q3 ^ 500) => have q140 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q139 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
            have q145 := (RankCircuits.Cash.L.negD _ _ 1 q144 (RankCircuits.Cash.L.packD _ _ q140) :); have q156 := (fun (q4 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q9 q13) 5) =>
            RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q14 q15 q148 q151 _ _ 1 6 (@RankCircuits.Cash.L.topD ℝ q5 q11) (RankCircuits.Cash.L.refute _ _ q100) (RankCircuits.Cash.L.negD _ _ 2 q147 q145)
            (RankCircuits.Cash.L.negD _ _ _ q154 q4) (@Eq.refl Bool true) :); have q157 := (RankCircuits.Cash.L.negD _ _ _ q154 (RankCircuits.Cash.L.refute _ _ q156) :); have q158 := (@RankCircuits.Cash.L.unpackD ℝ q5
            (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q150) RankCircuits.Cash.Proof.Kind.gt q157 :); have q1167 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q158 q1166
            (@RankCircuits.Cash.Proof.both ℝ _ _ q150 q9 q13 _ _ _ q149 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q12 _ _ (@Eq.refl Bool true)) q143) :); (RankCircuits.Cash.Proof.hfalse q1167 :)
          exact Classical.byContradiction q1168) : _ ≤ e.s⁻¹ ^ 500).trans T.far_c)

set_option maxHeartbeats 4000000 in
theorem target_upper :
    (1-e.s^30)*Z.mass ≤ dens (I e) T.Ry * ∏ i, T.w i := by
  refine (sandwich Z _ _ T.eq T.w_pos ?_).2
  intro x hx
  change x ∈ (Z : Set (Slope (I e))) at hx
  rw [T.eq] at hx
  intro i
  refine le_trans ?_ T.y_threshold
  have : 1 ≤ e.s⁻¹ ^ 30 := by (set_option backward.isDefEq.respectTransparency false in
                               let q2 := e.s
                               let q3 := q2⁻¹
                               let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                               let q6 := RankCircuits.Cash.Proof.pre q3 30 RankCircuits.Cash.Proof.eps
                               let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                               let q8 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps
                               let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                               have q10 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q7
                               have q11 := @RankCircuits.Cash.L.linkOne ℝ q5 RankCircuits.Cash.L.Rules.realLaw
                               have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q13 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.azl ℝ q5 q7)
                               have q15 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                               have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 15 15 q15) rfl
                               let q18 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 15 RankCircuits.Cash.Proof.eps)
                               have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 14 1 q15) rfl
                               let q21 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 14 RankCircuits.Cash.Proof.eps)
                               have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 7 7 q15) rfl
                               let q24 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 7 RankCircuits.Cash.Proof.eps)
                               have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 1 q15) rfl
                               let q27 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 6 RankCircuits.Cash.Proof.eps)
                               have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 3 q15) rfl
                               let q30 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 3 RankCircuits.Cash.Proof.eps)
                               have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q15) rfl
                               let q33 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps)
                               have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q15) rfl
                               have q36 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q2)
                               let q42 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                               have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q44 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q43
                               have q45 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q42)
                               have q46 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q44 q45
                               have q48 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2)
                                 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (ssmall e))
                               have q49 := RankCircuits.Cash.L.negD _ _ 1 q43 (RankCircuits.Cash.L.packD _ _ q48)
                               have q51 := fun (q41 : q2 ≤ 0) => have q47 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q46 q41 :); have q50 := (RankCircuits.Cash.L.intersect _ 5 2
                                 (RankCircuits.Cash.L.packD _ _ q47) q49 :); (RankCircuits.Cash.L.botD _ q50 :)
                               have q52 := fun (q35 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps)) 6) => have q40 := (fun (q37 : 0 < q2⁻¹) =>
                                 have q38 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q2 q2 _ _
                                 (@RankCircuits.Cash.Proof.normAtom ℝ _ q2) (@RankCircuits.Cash.Proof.normAtom ℝ _ q2) (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                                 (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q37 :); have q39 := (RankCircuits.Cash.L.intersect _ 1 _
                                 (RankCircuits.Cash.L.packD _ _ q38) q35 :); (RankCircuits.Cash.L.botD _ q39 :) :); (Or.elim (And.left (And.right q36)) q40 q51 :)
                               have q54 := fun (q32 : RankCircuits.Cash.L.D q33 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q34 _ _ _ (RankCircuits.Cash.L.refute _ _ q52) (RankCircuits.Cash.L.refute _ _ q52) q32 rfl
                               have q56 := fun (q29 : RankCircuits.Cash.L.D q30 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q31 _ _ _ (RankCircuits.Cash.L.refute _ _ q54) (RankCircuits.Cash.L.refute _ _ q52) q29 rfl
                               have q58 := fun (q26 : RankCircuits.Cash.L.D q27 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ _ _ (RankCircuits.Cash.L.refute _ _ q56) (RankCircuits.Cash.L.refute _ _ q56) q26 rfl
                               have q60 := fun (q23 : RankCircuits.Cash.L.D q24 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q25 _ _ _ (RankCircuits.Cash.L.refute _ _ q58) (RankCircuits.Cash.L.refute _ _ q52) q23 rfl
                               have q62 := fun (q20 : RankCircuits.Cash.L.D q21 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q22 _ _ _ (RankCircuits.Cash.L.refute _ _ q60) (RankCircuits.Cash.L.refute _ _ q60) q20 rfl
                               have q64 := fun (q17 : RankCircuits.Cash.L.D q18 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q19 _ _ _ (RankCircuits.Cash.L.refute _ _ q62) (RankCircuits.Cash.L.refute _ _ q52) q17 rfl
                               have q66 := fun (q14 : RankCircuits.Cash.L.D q7 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q16 _ _ _ (RankCircuits.Cash.L.refute _ _ q64) (RankCircuits.Cash.L.refute _ _ q64) q14 rfl
                               have q67 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                               have q68 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 1 _ q33 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q34)
                                 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q31
                               have q69 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q68 q28
                               have q70 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q69 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q25
                               have q71 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q70 q22
                               have q72 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q71 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q19
                               have q73 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q72 q16
                               have q74 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q75 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q73 q74) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                               have q77 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q78 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q79 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                               have q80 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q77 q78 q79
                               have q84 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q87 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                               have q88 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                               have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q90 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                               have q91 := RankCircuits.Cash.L.log2Upper _ _ q88 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q89 q90)
                               have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q15 rfl
                               have q93 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q93 rfl
                               have q95 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q92 q94 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                               have q96 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q87 q95 (RankCircuits.Cash.L.packD _ _ q91)
                               have q97 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q96
                               have q98 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1282514084988697458117, 0, 44642499999⟩) rfl
                               have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1282514084988697458117, 0, 44642499999⟩) (⟨1282514084988697458117, 0, 44642499999⟩) q15 rfl
                               have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1282514084988697458117, 0, 44642499999⟩) (⟨0, 740110674033720, 17856⟩) q93 rfl
                               have q101 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q99 q100 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                               have q102 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q97 q98 q101
                               have q103 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q2))
                               have q104 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Real.log q2)
                               let q105 := RankCircuits.Cash.Proof.pre (Real.log q2) 1 RankCircuits.Cash.Proof.eps
                               have q106 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q107 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Real.log q3)
                               let q108 := RankCircuits.Cash.Proof.pre (Real.log q3) 1 RankCircuits.Cash.Proof.eps
                               have q109 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               let q110 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q105
                               have q111 := @RankCircuits.Cash.Proof.ajs ℝ q5 q110 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q108)
                               have q112 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q104 q106) (RankCircuits.Cash.Proof.normNeg _ _ _ q107 q109) q111
                               have q113 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q112 q103
                               have q114 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q108 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q105 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q116 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q114 q115 q79
                               have q117 := RankCircuits.Cash.L.negD _ _ 4 q116 (RankCircuits.Cash.L.packD _ _ q113)
                               let q118 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q108
                               let q119 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q105
                               have q120 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q118 q119) RankCircuits.Cash.Proof.Kind.eq q117
                               have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨30, 0, 0⟩) (⟨30, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q108) rfl
                               have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨30, 0, 0⟩) (⟨30, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q105) rfl
                               have q123 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q121 q122 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                               have q124 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q102 (RankCircuits.Cash.Proof.heqMul _ _ _ q120 q123) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                 (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                               let q126 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q24) 1 RankCircuits.Cash.Proof.eps
                               let q127 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q27) 1 RankCircuits.Cash.Proof.eps
                               let q128 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q127
                               let q129 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q118 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q126)) q128
                               have q130 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q27
                               have q131 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q24
                               have q132 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q107
                               have q133 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q127 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               let q134 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q126
                               have q135 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q114 (@RankCircuits.Cash.Proof.azl ℝ q5 q134)
                               have q136 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q135 q133 (@RankCircuits.Cash.Proof.azr ℝ q5 q134)
                               have q137 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q130 q132 q131 q25 (@RankCircuits.Cash.Proof.ajs ℝ q5 q128 q118) q136
                               have q138 := @RankCircuits.Cash.L.weaken ℝ _ q24 1 3 rfl (RankCircuits.Cash.L.refute _ _ q60)
                               have q139 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q127 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q140 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q126 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q141 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q109 q140 q79
                               have q142 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q141 q139 q79
                               have q144 := fun (q125 : RankCircuits.Cash.L.D q129 3) => RankCircuits.Cash.L.orClash _ _ _ _ q137 q138 (RankCircuits.Cash.L.negD _ _ _ q142 q125)
                               have q145 := @RankCircuits.Cash.L.unpackD ℝ q5 q129 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q144)
                               have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q127) rfl
                               have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q108) rfl
                               have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q126) rfl
                               have q149 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q147 q148 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                               let q150 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q126
                               let q151 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q127
                               have q152 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q108) q150) q151
                               have q153 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q149 q146 q152
                               have q154 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 17856⟩) rfl
                               have q155 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                               have q156 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl
                               have q157 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨15625, 0, 0⟩) rfl
                               have q158 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q158 rfl
                               have q160 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q160 (@Eq.refl Bool true)
                               have q162 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                               have q163 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                 ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                               have q164 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q162 q163
                               have q165 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q88 q155 q156 q157 q159 q161 q164 (@Eq.refl Bool true)
                               have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q93 rfl
                               have q167 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q167 (@Eq.refl Bool true)
                               have q169 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                 ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                 ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                               have q170 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q168 q166 q169
                               have q171 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q154 q170 (RankCircuits.Cash.L.packD _ _ q165)
                               have q172 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                 ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                 ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q171
                               have q173 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨30, 0, 0⟩) rfl
                               have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨30, 0, 0⟩) (⟨0, 7463280, 17856⟩) q93 rfl
                               have q175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨30, 0, 0⟩) (⟨30, 0, 0⟩) q167 rfl
                               have q176 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨30, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                 ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 7463280, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                               have q177 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q175 q174 q176
                               have q178 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q172 q173 q177
                               have q179 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q145 q153) q178 (@RankCircuits.Cash.Proof.both ℝ _ _ q151 _ _ _ _ _
                                 (@RankCircuits.Cash.Proof.left1 ℝ _ _ q150 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q150 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q151 _)
                                 (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                               let q181 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q18) 1 RankCircuits.Cash.Proof.eps
                               let q182 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q21) 1 RankCircuits.Cash.Proof.eps
                               let q183 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q182
                               let q184 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q118 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q181)) q183
                               have q185 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q21
                               have q186 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q18
                               have q187 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q182 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               let q188 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q181
                               have q189 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q114 (@RankCircuits.Cash.Proof.azl ℝ q5 q188)
                               have q190 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q189 q187 (@RankCircuits.Cash.Proof.azr ℝ q5 q188)
                               have q191 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q185 q132 q186 q19 (@RankCircuits.Cash.Proof.ajs ℝ q5 q183 q118) q190
                               have q192 := @RankCircuits.Cash.L.weaken ℝ _ q18 1 3 rfl (RankCircuits.Cash.L.refute _ _ q64)
                               have q193 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q182 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q194 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q181 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q195 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q109 q194 q79
                               have q196 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q195 q193 q79
                               have q198 := fun (q180 : RankCircuits.Cash.L.D q184 3) => RankCircuits.Cash.L.orClash _ _ _ _ q191 q192 (RankCircuits.Cash.L.negD _ _ _ q196 q180)
                               have q199 := @RankCircuits.Cash.L.unpackD ℝ q5 q184 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q198)
                               have q200 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q182) rfl
                               have q201 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q108) rfl
                               have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q181) rfl
                               have q203 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q201 q202 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                               let q204 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q181
                               let q205 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q182
                               have q206 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q108) q204) q205
                               have q207 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q203 q200 q206
                               have q208 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q108 (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) (⟨0, 6, 0⟩) rfl
                               let q209 := RankCircuits.Cash.Proof.node q150 (RankCircuits.Cash.Proof.leaf ⟨30, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                 ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                               let q210 := RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ q108
                               let q211 := RankCircuits.Cash.Proof.node q209 q204
                               have q212 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q208 (@RankCircuits.Cash.Proof.aj ℝ q5 q209 q204) (@RankCircuits.Cash.Proof.aj ℝ q5 q210 q211)
                               let q213 := RankCircuits.Cash.Proof.node q205 q151
                               have q214 := @RankCircuits.Cash.Proof.aj ℝ q5 q213 (RankCircuits.Cash.Proof.leaf ⟨0, 7463280, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                 ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                               have q215 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q151 q205) q214
                               have q216 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q210 q211) (RankCircuits.Cash.Proof.node q213 (RankCircuits.Cash.Proof.leaf ⟨0, 7463280, 17856⟩ (RankCircuits.Cash.Proof.pre
                                 (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                               have q217 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q212 q215 q216
                               have q218 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q179 (RankCircuits.Cash.Proof.heqMul _ _ _ q199 q207) q217
                               have q219 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q108 (⟨30, 0, 0⟩) (⟨0, 6, 0⟩) (⟨24, 0, 0⟩) rfl
                               let q220 := RankCircuits.Cash.Proof.leaf ⟨24, 0, 0⟩ q108
                               have q221 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1282514084988697458117, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps) q220
                               have q222 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q219 q221
                               let q223 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1282514084988697458117, 0, 44642499999⟩ RankCircuits.Cash.Proof.eps) q220
                               have q224 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q222 (@RankCircuits.Cash.Proof.aj ℝ q5 q223 q211)
                               have q225 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨0, 740110674033720, 17856⟩) (⟨0, 7463280, 17856⟩) (⟨0, 740110681497000, 17856⟩) rfl
                               let q226 := RankCircuits.Cash.Proof.leaf ⟨30, 0, 0⟩ q105
                               have q227 := @RankCircuits.Cash.Proof.aj ℝ q5 q226 (RankCircuits.Cash.Proof.leaf ⟨0, 740110681497000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                 ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                               have q228 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q225 q227
                               let q229 := RankCircuits.Cash.Proof.node q226 (RankCircuits.Cash.Proof.leaf ⟨0, 740110681497000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                 ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                               have q230 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q228 (@RankCircuits.Cash.Proof.aj ℝ q5 q213 q229)
                               have q231 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q223 q211) (RankCircuits.Cash.Proof.node q213 q229)
                               have q232 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q224 q230 q231
                               have q233 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q124 q218 q232
                               have q234 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl
                               have q235 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q126 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                               have q236 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q126 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                               have q237 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q126) q183 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q126) RankCircuits.Cash.Proof.z q183 q236
                                 (@RankCircuits.Cash.Proof.azl ℝ q5 q183)
                               have q238 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q131 q185 q22 q235 q237
                               have q239 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q236 q193 q79
                               have q240 := RankCircuits.Cash.L.negD _ _ 4 q239 (RankCircuits.Cash.L.packD _ _ q238)
                               have q241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q126) rfl
                               have q242 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q182) rfl
                               have q243 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q241 q242 (@RankCircuits.Cash.Proof.aj ℝ _ q134 _)
                               have q244 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q234 q243 q240
                               have q245 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q134 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q182)) RankCircuits.Cash.Proof.Kind.eq q244
                               have q246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q126) rfl
                               have q247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q182) rfl
                               have q248 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q246 q247 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                               let q250 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q30) 1 RankCircuits.Cash.Proof.eps
                               let q251 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q33) 1 RankCircuits.Cash.Proof.eps
                               let q252 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q251
                               let q253 := RankCircuits.Cash.Proof.node q118 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q250) q252)
                               have q254 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q33
                               have q255 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q30
                               have q256 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q251 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               let q257 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q250
                               have q258 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q256 (@RankCircuits.Cash.Proof.azr ℝ q5 q257)
                               have q259 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q114 q258 (@RankCircuits.Cash.Proof.azl ℝ q5 q257)
                               have q260 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q254 q132 q255 q31 (@RankCircuits.Cash.Proof.ajs ℝ q5 q252 q118) q259
                               have q261 := @RankCircuits.Cash.L.weaken ℝ _ q30 1 3 rfl (RankCircuits.Cash.L.refute _ _ q56)
                               have q262 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q250 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q263 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q251 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q264 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q262 q263 q79
                               have q265 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q109 q264 q79
                               have q267 := fun (q249 : RankCircuits.Cash.L.D q253 3) => RankCircuits.Cash.L.orClash _ _ _ _ q260 q261 (RankCircuits.Cash.L.negD _ _ _ q265 q249)
                               have q268 := @RankCircuits.Cash.L.unpackD ℝ q5 q253 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q267)
                               have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q108) rfl
                               have q270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q250) rfl
                               have q271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q251) rfl
                               have q272 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q270 q271 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                               let q273 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q108
                               let q274 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q251
                               have q275 := @RankCircuits.Cash.Proof.aj ℝ q5 q273 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q250) q274)
                               have q276 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q269 q272 q275
                               have q277 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q250 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                               have q278 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q250 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                               have q279 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q250) q128 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q250) RankCircuits.Cash.Proof.z q128 q278
                                 (@RankCircuits.Cash.Proof.azl ℝ q5 q128)
                               have q280 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q255 q130 q28 q277 q279
                               have q281 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q278 q139 q79
                               have q282 := RankCircuits.Cash.L.negD _ _ 4 q281 (RankCircuits.Cash.L.packD _ _ q280)
                               have q283 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q250) rfl
                               have q284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q127) rfl
                               have q285 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q283 q284 (@RankCircuits.Cash.Proof.aj ℝ _ q257 _)
                               have q286 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q234 q285 q282
                               have q287 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q257 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q127)) RankCircuits.Cash.Proof.Kind.eq q286
                               have q288 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q250) rfl
                               have q289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q127) rfl
                               have q290 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q288 q289 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                               have q291 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q250 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                               let q292 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q127
                               have q293 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q291 (@RankCircuits.Cash.Proof.azl ℝ q5 q292)
                               have q294 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q293 (@RankCircuits.Cash.Proof.aj ℝ q5 q292 q274)
                               have q295 := @RankCircuits.Cash.Proof.aj ℝ q5 q273 (RankCircuits.Cash.Proof.node q292 q274)
                               have q296 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q294 q295
                               have q297 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q268 q276) (RankCircuits.Cash.Proof.heqMul _ _ _ q287 q290) q296
                               have q298 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q245 q248) q297 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q273 _ _ _ _
                                 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q273) (@RankCircuits.Cash.Proof.right0 ℝ _ q292 q274 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q292) (@RankCircuits.Cash.Proof.aj ℝ _ _ q274))
                                 (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                               have q299 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q108 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                               have q300 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q108 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                               have q301 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q108) q252 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q108) RankCircuits.Cash.Proof.z q252 q300
                                 (@RankCircuits.Cash.Proof.azl ℝ q5 q252)
                               have q302 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q132 q254 q34 q299 q301
                               have q303 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q300 q263 q79
                               have q304 := RankCircuits.Cash.L.negD _ _ 4 q303 (RankCircuits.Cash.L.packD _ _ q302)
                               have q305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q108) rfl
                               have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q251) rfl
                               have q307 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q305 q306 (@RankCircuits.Cash.Proof.aj ℝ _ q118 _)
                               have q308 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q234 q307 q304
                               have q309 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q118 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q251)) RankCircuits.Cash.Proof.Kind.eq q308
                               have q310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q108) rfl
                               have q311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q251) rfl
                               have q312 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q310 q311 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                               have q314 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl
                               have q315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q15 rfl
                               have q316 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                               have q317 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl
                               have q318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q15 rfl
                               have q319 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                               have q320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q15 rfl
                               have q321 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                               have q322 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q88 q88 q156 q156 q320 q321
                               have q323 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q322 q88 q317 q156 q318 q319
                               have q324 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q323 q323 q314 q314 q315 q316
                               have q325 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨64, 0, 0⟩) rfl
                               have q326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q15 rfl
                               have q327 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q324 q155 q325 q157 q326 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                               have q328 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999⟩) rfl
                               have q329 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1000000, 0, 0⟩) rfl
                               have q330 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                               have q331 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                               have q332 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q333 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q332 q331 q79
                               have q334 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q11 q327 q328 q329 q330 q333
                               have q335 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q15 rfl
                               have q336 := RankCircuits.Cash.L.posScaleD _ _ _ _ q328 q335 q67
                               have q337 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                               have q338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q15 rfl
                               have q339 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 1000000) q338
                               have q340 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q339 q335
                               have q341 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 1000000) q340
                               have q342 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q341 q44 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                               have q343 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q342 (And.right (ssmall e))
                               have q344 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q42) rfl
                               have q345 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q330 q344 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                               have q346 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q329 q345 (RankCircuits.Cash.L.packD _ _ q343)
                               have q347 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q42 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                               have q348 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q77 q347 q79
                               have q349 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q15 rfl
                               have q350 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q42) rfl
                               have q351 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q349 q350 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                               have q352 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q328 q351 (RankCircuits.Cash.L.negD _ _ _ q348 q346)
                               have q353 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q104
                               have q354 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                               have q355 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q42)
                               have q356 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q354 q355
                               have q357 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q358 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                               have q359 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q358 (@RankCircuits.Cash.Proof.azr ℝ q5 q119)
                               have q360 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q357 q359 (@RankCircuits.Cash.Proof.azl ℝ q5 q119)
                               have q362 := fun (q313 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                 ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q119 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q353 q334 q356 q360 1 _ _ _
                                 (RankCircuits.Cash.L.packD _ _ q48) q336 q352 q313 (@Eq.refl Bool true)
                               have q363 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q357 (@RankCircuits.Cash.Proof.both ℝ _ q119 _ q110 _ _ _ _ q106 q358 q79) q79
                               have q364 := RankCircuits.Cash.L.negD _ _ _ q363 (RankCircuits.Cash.L.refute _ _ q362)
                               have q365 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                 ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q110 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) RankCircuits.Cash.Proof.Kind.ge q364
                               have q366 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨30, 0, 0⟩) (⟨0, 30, 0⟩) q167 rfl
                               have q367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨30, 0, 0⟩) (⟨0, 30, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q105) rfl
                               have q368 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨30, 0, 0⟩) (⟨0, 180, 0⟩) q93 rfl
                               have q369 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q367 q368 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                               let q370 := RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ q105
                               have q371 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                 ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q370 (RankCircuits.Cash.Proof.leaf ⟨0, 180, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                               have q372 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q366 q369 q371
                               have q373 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q365 q173 q372
                               have q374 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                               have q375 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                               have q376 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                 ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                               have q377 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q375 q376
                               have q378 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q88 q377)
                               have q379 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q380 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q375 q379 q79
                               have q381 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q15 rfl
                               have q382 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q93 rfl
                               have q383 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q381 q382 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                               have q384 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q374 q383 (RankCircuits.Cash.L.negD _ _ 1 q380 q378)
                               have q385 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                               have q386 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q77 q385 q79
                               have q387 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                 (RankCircuits.Cash.L.negD _ _ _ q386 q384)
                               have q388 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1282514084988697458117, 0, 44642499999⟩) (⟨0, 1282514084988697458117, 44642499999⟩) q15 rfl
                               have q389 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1282514084988697458117, 0, 44642499999⟩) (⟨740110684711260, 0, 17856⟩) q93 rfl
                               have q390 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q388 q389 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                               have q391 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q387 q98 q390
                               have q392 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                 ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1282514084988697458117, 44642499999⟩ RankCircuits.Cash.Proof.eps)
                               have q393 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨0, 180, 0⟩) (⟨740110684711260, 0, 17856⟩) (⟨740110681497000, 0, 17856⟩) rfl
                               have q394 := @RankCircuits.Cash.Proof.aj ℝ q5 q370 (RankCircuits.Cash.Proof.leaf ⟨740110681497000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                 ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                               have q395 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q393 q394
                               let q396 := RankCircuits.Cash.Proof.node q370 (RankCircuits.Cash.Proof.leaf ⟨740110681497000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                 ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                               have q397 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1282514084988697458117, 44642499999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                 ⟨0, 30, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q396
                               have q398 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q392 q395 q397
                               have q399 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q373 q391 q398
                               have q400 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q181 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                               have q401 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q181 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                               let q402 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q181
                               have q403 := @RankCircuits.Cash.Proof.left0 ℝ _ q402 q9 q204 RankCircuits.Cash.Proof.z q9 q401 (@RankCircuits.Cash.Proof.azl ℝ q5 q9)
                               have q404 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q186 q10 q16 q400 q403
                               have q405 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q401 q84 q79
                               have q406 := RankCircuits.Cash.L.negD _ _ 4 q405 (RankCircuits.Cash.L.packD _ _ q404)
                               have q407 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q181) rfl
                               have q408 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
                               have q409 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q407 q408 (@RankCircuits.Cash.Proof.aj ℝ _ q188 _)
                               have q410 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q234 q409 q406
                               have q411 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q188 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q8)) RankCircuits.Cash.Proof.Kind.eq q410
                               have q412 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q181) rfl
                               have q413 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) rfl
                               have q414 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q412 q413 (@RankCircuits.Cash.Proof.aj ℝ q5 q402 q9)
                               have q415 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q399 (RankCircuits.Cash.Proof.heqMul _ _ _ q411 q414) (@RankCircuits.Cash.Proof.both ℝ _ _ q396 q402 q9 _ _ _
                                 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q402 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q402) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q396 q9)
                                 (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                               have q416 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q309 q312) q415 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                               have q417 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q108 (⟨0, 8, 0⟩) (⟨0, 16, 0⟩) (⟨0, 24, 0⟩) rfl
                               let q418 := RankCircuits.Cash.Proof.leaf ⟨0, 24, 0⟩ q108
                               have q419 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1282514084988697458117, 44642499999⟩ RankCircuits.Cash.Proof.eps) q418
                               have q420 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q417 q419
                               let q421 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q126
                               have q422 := @RankCircuits.Cash.Proof.aj ℝ q5 q421 (RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                 ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                               let q423 := RankCircuits.Cash.Proof.node q421 (RankCircuits.Cash.Proof.leaf ⟨0, 30, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                 ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                               have q424 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q422 (@RankCircuits.Cash.Proof.aj ℝ q5 q423 q402)
                               let q425 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1282514084988697458117, 44642499999⟩ RankCircuits.Cash.Proof.eps) q418
                               let q426 := RankCircuits.Cash.Proof.node q423 q402
                               have q427 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q420 q424 (@RankCircuits.Cash.Proof.aj ℝ q5 q425 q426)
                               have q428 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q251 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                               let q429 := RankCircuits.Cash.Proof.node q396 q9
                               have q430 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q428 (@RankCircuits.Cash.Proof.azl ℝ q5 q429)
                               let q431 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q182) q292
                               have q432 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q430 (@RankCircuits.Cash.Proof.aj ℝ q5 q431 q429)
                               have q433 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q425 q426) (RankCircuits.Cash.Proof.node q431 q429)
                               have q434 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q427 q432 q433
                               have q435 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q298 q416 q434
                               have q436 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q181 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                               have q437 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q126 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                               have q438 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨30, 0, 0⟩) (⟨0, 30, 0⟩) rfl
                               have q439 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q437 q438 q79
                               have q440 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q439 q436 q79
                               have q441 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1282514084988697458117, 0, 44642499999⟩) (⟨0, 1282514084988697458117, 44642499999⟩) rfl
                               have q442 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q108 (⟨24, 0, 0⟩) (⟨0, 24, 0⟩) rfl
                               have q443 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q441 q442 q79
                               have q444 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q443 q440 q79
                               have q445 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q105 (⟨30, 0, 0⟩) (⟨0, 30, 0⟩) rfl
                               have q446 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨0, 740110681497000, 17856⟩) (⟨740110681497000, 0, 17856⟩) rfl
                               have q447 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q445 q446 q79
                               have q448 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q447 (@RankCircuits.Cash.Proof.azl ℝ q5 q9)
                               have q449 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q182 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                               have q450 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q127 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                               have q451 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q449 q450 q79
                               have q452 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q451 q448 (@RankCircuits.Cash.Proof.azl ℝ q5 q9)
                               have q453 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q444 q452 (@RankCircuits.Cash.Proof.azl ℝ q5 q9)
                               have q454 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q233 q435 q453
                               have q455 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q457 := fun (q1 : ¬1 ≤ q3 ^ 30) => have q76 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q75 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                 have q81 := (RankCircuits.Cash.L.negD _ _ 1 q80 (RankCircuits.Cash.L.packD _ _ q76) :); have q83 := (fun (q4 : RankCircuits.Cash.L.D q9 5) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q10 q11 q13
                                 (@RankCircuits.Cash.Proof.azr ℝ q5 q9) _ _ 2 _ (RankCircuits.Cash.L.refute _ _ q66) q67 q81 q4 rfl :); have q85 := (RankCircuits.Cash.L.negD _ _ _ q84 (RankCircuits.Cash.L.refute _ _ q83) :);
                                 have q86 := (@RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8) RankCircuits.Cash.Proof.Kind.gt q85 :);
                                 have q456 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q86 q454 q455 :); (RankCircuits.Cash.Proof.hfalse q456 :)
                               exact Classical.byContradiction q457)
  match i with
  | none => simpa using (zero_le_one.trans this)
  | some i =>
    rw [dir_some, dir_some]
    linarith only [hx i, (T.range i).2, this]

set_option maxHeartbeats 4000000 in
theorem tile_mass (k : T.Key) :
    dens (I e) (T.Rx k) * (∏ i, T.side i) ≤ (T.tile k).mass ∧
    (1-e.s^30)*(T.tile k).mass ≤ dens (I e) (T.Rx k) * (∏ i, T.side i) := by
  apply sandwich _ _ _ rfl T.side_pos
  intro x hx
  have := one_le_radius_dir (T.center k)
  intro i
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) this)
  match i with
  | none => simp; positivity
  | some i => exact (hx i).trans (by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := e.s
                                      let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                      let q5 := RankCircuits.Cash.Proof.pre (side T i) 1 RankCircuits.Cash.Proof.eps
                                      let q6 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q5
                                      let q7 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q6) 1 RankCircuits.Cash.Proof.eps
                                      let q8 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                      let q9 := RankCircuits.Cash.Proof.pre q2 60 RankCircuits.Cash.Proof.eps
                                      let q10 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                      let q11 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q10) 1 RankCircuits.Cash.Proof.eps
                                      let q12 := RankCircuits.Cash.Proof.node q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
                                      have q13 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q6
                                      have q14 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q10
                                      have q16 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                      have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 30 30 q16) rfl
                                      let q19 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 30 RankCircuits.Cash.Proof.eps)
                                      have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 15 15 q16) rfl
                                      let q22 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 15 RankCircuits.Cash.Proof.eps)
                                      have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 14 1 q16) rfl
                                      let q25 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 14 RankCircuits.Cash.Proof.eps)
                                      have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 7 7 q16) rfl
                                      let q28 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 7 RankCircuits.Cash.Proof.eps)
                                      have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 1 q16) rfl
                                      let q31 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 6 RankCircuits.Cash.Proof.eps)
                                      have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q16) rfl
                                      let q34 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 3 RankCircuits.Cash.Proof.eps)
                                      have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q16) rfl
                                      let q37 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps)
                                      have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q16) rfl
                                      have q39 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)
                                        (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (ssmall e))
                                      have q41 := fun (q36 : RankCircuits.Cash.L.D q37 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q38 1 1 _ (RankCircuits.Cash.L.packD _ _ q39) (RankCircuits.Cash.L.packD _ _ q39) q36 rfl
                                      have q43 := fun (q33 : RankCircuits.Cash.L.D q34 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q35 _ 1 _ (RankCircuits.Cash.L.refute _ _ q41) (RankCircuits.Cash.L.packD _ _ q39) q33 rfl
                                      have q45 := fun (q30 : RankCircuits.Cash.L.D q31 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q32 _ _ _ (RankCircuits.Cash.L.refute _ _ q43) (RankCircuits.Cash.L.refute _ _ q43) q30 rfl
                                      have q47 := fun (q27 : RankCircuits.Cash.L.D q28 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q29 _ 1 _ (RankCircuits.Cash.L.refute _ _ q45) (RankCircuits.Cash.L.packD _ _ q39) q27 rfl
                                      have q49 := fun (q24 : RankCircuits.Cash.L.D q25 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ _ _ (RankCircuits.Cash.L.refute _ _ q47) (RankCircuits.Cash.L.refute _ _ q47) q24 rfl
                                      have q51 := fun (q21 : RankCircuits.Cash.L.D q22 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q23 _ 1 _ (RankCircuits.Cash.L.refute _ _ q49) (RankCircuits.Cash.L.packD _ _ q39) q21 rfl
                                      have q53 := fun (q18 : RankCircuits.Cash.L.D q19 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _ (RankCircuits.Cash.L.refute _ _ q51) (RankCircuits.Cash.L.refute _ _ q51) q18 rfl
                                      have q55 := fun (q15 : RankCircuits.Cash.L.D q10 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q17 _ _ _ (RankCircuits.Cash.L.refute _ _ q53) (RankCircuits.Cash.L.refute _ _ q53) q15 rfl
                                      have q56 := @RankCircuits.Cash.Rules.div_rule ℝ q4 (side T i) 2
                                      have q57 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (side T i)
                                      have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q16 rfl
                                      have q59 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q58
                                      have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q5) rfl
                                      have q61 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q57 q59 q60
                                      have q62 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 1 _ q37 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q38)
                                        (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q35
                                      have q63 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q62 q32
                                      have q64 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q63 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q29
                                      have q65 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q64 q26
                                      have q66 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q65 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q23
                                      have q67 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q66 q20
                                      have q68 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q67 q17
                                      have q69 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q70 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q56 q61) (RankCircuits.Cash.Proof.normNeg _ _ _ q68 q69) (@RankCircuits.Cash.Proof.ajs ℝ _ q6 _)
                                      have q72 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q73 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                      have q74 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                      have q75 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q72 q73 q74
                                      have q77 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                      have q78 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q69 q77 q74
                                      have q79 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q9) q6 q10 RankCircuits.Cash.Proof.z q6 q72 (@RankCircuits.Cash.Proof.azl ℝ q4 q6)
                                      have q80 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q81 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q80 (@RankCircuits.Cash.Proof.azr ℝ q4 q8)
                                      have q82 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
                                      have q83 := RankCircuits.Cash.L.posScaleD _ _ _ _ q82 q60 (@RankCircuits.Cash.L.topD ℝ _ _)
                                      have q87 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                      have q88 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                      have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q90 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                      have q91 := RankCircuits.Cash.L.log2Upper _ _ q88 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q89 q90)
                                      have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q16 rfl
                                      have q93 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q93 rfl
                                      have q95 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q92 q94 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q96 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q87 q95 (RankCircuits.Cash.L.packD _ _ q91)
                                      have q97 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                        (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q96
                                      have q98 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨34243272847595854562817, 0, 892849999999⟩) rfl
                                      have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨34243272847595854562817, 0, 892849999999⟩) (⟨34243272847595854562817, 0, 892849999999⟩) q16 rfl
                                      have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨34243272847595854562817, 0, 892849999999⟩) (⟨0, 988051984964286, 17856⟩) q93 rfl
                                      have q101 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q99 q100 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q102 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q97 q98 q101
                                      let q104 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 100 RankCircuits.Cash.Proof.eps)
                                      let q105 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q104) 1 RankCircuits.Cash.Proof.eps
                                      let q106 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q105
                                      let q107 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                      let q108 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q107) 1 RankCircuits.Cash.Proof.eps
                                      let q109 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q108
                                      let q110 := RankCircuits.Cash.Proof.node q106 q109
                                      have q111 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q104
                                      have q112 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q107
                                      have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 12 12 q16) rfl
                                      have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 6 q16) rfl
                                      have q119 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q63 q118
                                      have q120 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q119 q117
                                      have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 24 1 q16) rfl
                                      have q122 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q120 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q121
                                      have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 25 25 q16) rfl
                                      have q124 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q122 q123
                                      have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 50 50 q16) rfl
                                      have q126 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q124 q125
                                      have q127 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q128 := @RankCircuits.Cash.Proof.aj ℝ q4 q104 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                      have q129 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q126 (RankCircuits.Cash.Proof.normNeg _ _ _ q57 q127) q128
                                      have q130 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q129 (@side_small e Z T i)
                                      have q131 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q132 := @RankCircuits.Cash.Proof.left1 ℝ _ q104 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5) q107 RankCircuits.Cash.Proof.z q104 q131 (@RankCircuits.Cash.Proof.azr ℝ q4 q104)
                                      have q133 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q108 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      let q134 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q108
                                      have q135 := @RankCircuits.Cash.Proof.left1 ℝ _ q106 q109 q134 RankCircuits.Cash.Proof.z q106 q133 (@RankCircuits.Cash.Proof.azr ℝ q4 q106)
                                      have q139 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                      have q140 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                      have q141 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q142 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q140 q141
                                      have q143 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q88 q142)
                                      have q144 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q145 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q140 q144 q74
                                      have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q16 rfl
                                      have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q93 rfl
                                      have q148 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q146 q147 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q149 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q139 q148 (RankCircuits.Cash.L.negD _ _ 1 q145 q143)
                                      have q150 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q151 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                      have q152 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q150 q151 q74
                                      have q153 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                        (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                        (RankCircuits.Cash.L.negD _ _ _ q152 q149)
                                      have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨34243272847595854562817, 0, 892849999999⟩) (⟨0, 34243272847595854562817, 892849999999⟩) q16 rfl
                                      have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨34243272847595854562817, 0, 892849999999⟩) (⟨988051999218863, 0, 17856⟩) q93 rfl
                                      have q156 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q154 q155 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q157 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q153 q98 q156
                                      have q158 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 50 RankCircuits.Cash.Proof.eps))
                                      let q159 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 50 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                                      have q160 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q159 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q161 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q159 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      let q162 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q159
                                      let q163 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q159
                                      have q164 := @RankCircuits.Cash.Proof.left1 ℝ _ q106 q162 q163 RankCircuits.Cash.Proof.z q106 q161 (@RankCircuits.Cash.Proof.azr ℝ q4 q106)
                                      have q165 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q158 q111 q125 q160 q164
                                      have q166 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q165)
                                      have q167 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q105) (@Eq.refl Bool true)
                                      have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q159) (@Eq.refl Bool true)
                                      have q169 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q105) q163
                                      have q170 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q167 q168 q169
                                      have q171 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q157 (RankCircuits.Cash.Proof.heqMul _ _ _ q166 q170) (@RankCircuits.Cash.Proof.right0 ℝ _ _ q163 _ _ _
                                        (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q163))
                                      have q172 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q173 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨988051999218863, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q174 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q172 q173
                                      have q175 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 34243272847595854562817, 892849999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                        ⟨988051999218863, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q176 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q174 q175
                                      let q177 := RankCircuits.Cash.Proof.node q163 q109
                                      have q178 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 34243272847595854562817, 892849999999⟩ RankCircuits.Cash.Proof.eps)
                                        (RankCircuits.Cash.Proof.leaf ⟨988051999218863, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q177
                                      have q179 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q176 (@RankCircuits.Cash.Proof.ajs ℝ q4 q109 q163) q178
                                      have q181 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨34243272847595854562817, 0, 892849999999⟩) (⟨0, 34243272847595854562817, 892849999999⟩) rfl
                                      have q182 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 988051984964286, 17856⟩) (⟨988051999218863, 0, 17856⟩) (⟨14254577, 0, 17856⟩) rfl
                                      have q183 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q181 q182 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                      have q184 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨14254577, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q177
                                      have q185 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q183 q184
                                      have q187 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q28
                                      have q188 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q25
                                      let q189 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q28) 1 RankCircuits.Cash.Proof.eps
                                      have q190 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q189 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q191 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q189 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      let q192 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q25) 1 RankCircuits.Cash.Proof.eps
                                      let q193 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q192
                                      have q194 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q191 (@RankCircuits.Cash.Proof.azr ℝ q4 q193)
                                      have q195 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q187 q188 q26 q190 q194
                                      have q196 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q195)
                                      have q197 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q192) (@Eq.refl Bool true)
                                      have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q189) (@Eq.refl Bool true)
                                      let q199 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q192
                                      let q200 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q189
                                      have q201 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q197 q198 (@RankCircuits.Cash.Proof.aj ℝ q4 q199 q200)
                                      have q202 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q37
                                      let q203 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                      let q204 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q203
                                      have q205 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q204
                                      let q206 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q204) 1 RankCircuits.Cash.Proof.eps
                                      have q207 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q206 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q208 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q206 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      let q209 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q37) 1 RankCircuits.Cash.Proof.eps
                                      let q210 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q209
                                      have q211 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q208 (@RankCircuits.Cash.Proof.azr ℝ q4 q210)
                                      have q212 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q205 q202 q38 q207 q211
                                      have q213 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q212)
                                      have q214 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q209) (@Eq.refl Bool true)
                                      have q215 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 16, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q206) rfl
                                      let q216 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q209
                                      let q217 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q206
                                      have q218 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q214 q215 (@RankCircuits.Cash.Proof.aj ℝ q4 q216 q217)
                                      have q219 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q196 q201) (RankCircuits.Cash.Proof.heqMul _ _ _ q213 q218)
                                        (@RankCircuits.Cash.Proof.both ℝ _ q199 q200 q216 q217 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q199 q216) (@RankCircuits.Cash.Proof.aj ℝ _ q200 q217) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                      have q220 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q31
                                      let q221 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 12 RankCircuits.Cash.Proof.eps)
                                      have q222 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q221
                                      let q223 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q31) 1 RankCircuits.Cash.Proof.eps
                                      have q224 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q223 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q225 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q223 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      let q226 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q221) 1 RankCircuits.Cash.Proof.eps
                                      let q227 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q226
                                      have q228 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q225 (@RankCircuits.Cash.Proof.azr ℝ q4 q227)
                                      have q229 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q220 q222 q118 q224 q228
                                      have q230 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q229)
                                      have q231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q226) (@Eq.refl Bool true)
                                      have q232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q223) (@Eq.refl Bool true)
                                      let q233 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q226
                                      let q234 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q223
                                      have q235 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q231 q232 (@RankCircuits.Cash.Proof.aj ℝ q4 q233 q234)
                                      let q236 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 25 RankCircuits.Cash.Proof.eps)
                                      have q237 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q236
                                      let q238 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q236) 1 RankCircuits.Cash.Proof.eps
                                      have q239 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q238 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q240 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q238 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q241 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q159)
                                      have q242 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q240 q241
                                      have q243 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q237 q158 q123 q239 q242
                                      have q244 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q243)
                                      have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q159) rfl
                                      have q246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q238) (@Eq.refl Bool true)
                                      let q247 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q238
                                      have q248 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q245 q246 (@RankCircuits.Cash.Proof.aj ℝ q4 q162 q247)
                                      let q250 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q109
                                      have q256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q108) (@Eq.refl Bool true)
                                      have q257 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q7) (@Eq.refl Bool true)
                                      have q258 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q93 rfl
                                      let q259 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                      have q260 := @RankCircuits.Cash.Proof.aj ℝ q4 q259 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q261 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q257 q258 q260
                                      let q262 := RankCircuits.Cash.Proof.node q259 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q263 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q261 q256 (@RankCircuits.Cash.Proof.aj ℝ q4 q262 q134)
                                      have q265 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q22
                                      have q266 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q19
                                      let q267 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q22) 1 RankCircuits.Cash.Proof.eps
                                      have q268 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q267 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q269 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q267 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      let q270 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q19) 1 RankCircuits.Cash.Proof.eps
                                      let q271 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q270
                                      have q272 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q269 (@RankCircuits.Cash.Proof.azr ℝ q4 q271)
                                      have q273 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q265 q266 q20 q268 q272
                                      have q274 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q273)
                                      have q275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q270) (@Eq.refl Bool true)
                                      have q276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q267) (@Eq.refl Bool true)
                                      let q277 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q270
                                      let q278 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q267
                                      have q279 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q275 q276 (@RankCircuits.Cash.Proof.aj ℝ q4 q277 q278)
                                      let q282 := RankCircuits.Cash.Proof.node q199 q216
                                      let q283 := RankCircuits.Cash.Proof.node q233 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q162 q134) q277)
                                      let q284 := RankCircuits.Cash.Proof.node q282 q283
                                      have q285 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q282 q283) (@RankCircuits.Cash.Proof.aj ℝ q4 q262 q284)
                                      let q286 := RankCircuits.Cash.Proof.node q234 q200
                                      have q287 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q200 q234) (@RankCircuits.Cash.Proof.aj ℝ q4 q278 q286)
                                      let q288 := RankCircuits.Cash.Proof.node q278 q286
                                      let q289 := RankCircuits.Cash.Proof.node q247 q217
                                      have q290 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q287 (@RankCircuits.Cash.Proof.ajs ℝ q4 q217 q247) (@RankCircuits.Cash.Proof.aj ℝ q4 q288 q289)
                                      let q291 := RankCircuits.Cash.Proof.node q288 q289
                                      have q292 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q262 q284) q291
                                      have q293 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q285 q290 q292
                                      have q295 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q159 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                      have q296 := @RankCircuits.Cash.Proof.both ℝ _ q163 q109 q162 q134 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q295 q133 q74
                                      have q297 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.node q162 q134) q277 q177 RankCircuits.Cash.Proof.z q277 q296 (@RankCircuits.Cash.Proof.azl ℝ q4 q277)
                                      have q298 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q297 (@RankCircuits.Cash.Proof.aj ℝ q4 q233 q277)
                                      let q299 := RankCircuits.Cash.Proof.node q233 q277
                                      have q300 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q298 (@RankCircuits.Cash.Proof.aj ℝ q4 q282 q299)
                                      have q301 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨14254577, 0, 17856⟩) (⟨0, 1, 0⟩) (⟨14236720, 0, 17856⟩) rfl
                                      have q302 := @RankCircuits.Cash.Proof.aj ℝ q4 q259 (RankCircuits.Cash.Proof.leaf ⟨14236720, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q303 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q301 q302
                                      let q304 := RankCircuits.Cash.Proof.node q259 (RankCircuits.Cash.Proof.leaf ⟨14236720, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      let q305 := RankCircuits.Cash.Proof.node q282 q299
                                      have q306 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q303 q300 (@RankCircuits.Cash.Proof.aj ℝ q4 q304 q305)
                                      have q307 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q304 q305) q291
                                      have q308 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q306 q307
                                      let q311 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q206
                                      let q312 := RankCircuits.Cash.Proof.node q193 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q267) q311)
                                      have q313 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q192 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q314 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q206 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      let q315 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q267
                                      have q316 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q314 (@RankCircuits.Cash.Proof.azr ℝ q4 q315)
                                      have q317 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q313 q316 (@RankCircuits.Cash.Proof.azl ℝ q4 q315)
                                      have q318 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q188 q205 q265 q23 (@RankCircuits.Cash.Proof.aj ℝ q4 q193 q311) q317
                                      have q319 := @RankCircuits.Cash.L.weaken ℝ _ q22 1 3 rfl (RankCircuits.Cash.L.refute _ _ q51)
                                      have q320 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q192 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q321 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q267 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q322 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q206 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q323 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q267) q311 q315 (RankCircuits.Cash.Proof.leaf
                                        ⟨0, 1, 0⟩ q206) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q321 q322 q74
                                      have q324 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q320 q323 q74
                                      have q326 := fun (q310 : RankCircuits.Cash.L.D q312 3) => RankCircuits.Cash.L.orClash _ _ _ _ q318 q319 (RankCircuits.Cash.L.negD _ _ _ q324 q310)
                                      have q327 := @RankCircuits.Cash.L.unpackD ℝ q4 q312 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q326)
                                      have q328 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q192) rfl
                                      have q329 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q267) rfl
                                      have q330 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q206) rfl
                                      let q331 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q267
                                      let q332 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q206
                                      have q333 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q329 q330 (@RankCircuits.Cash.Proof.aj ℝ q4 q331 q332)
                                      let q334 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q192
                                      have q335 := @RankCircuits.Cash.Proof.aj ℝ q4 q334 (RankCircuits.Cash.Proof.node q331 q332)
                                      have q336 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q328 q333 q335
                                      have q337 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q34
                                      let q338 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q34) 1 RankCircuits.Cash.Proof.eps
                                      have q339 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q338 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q340 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q338 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      let q341 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q223
                                      have q342 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q340 (@RankCircuits.Cash.Proof.azr ℝ q4 q341)
                                      have q343 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q337 q220 q32 q339 q342
                                      have q344 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q343)
                                      have q345 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q223) rfl
                                      have q346 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q338) (@Eq.refl Bool true)
                                      let q347 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q223
                                      let q348 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q338
                                      have q349 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q345 q346 (@RankCircuits.Cash.Proof.aj ℝ q4 q347 q348)
                                      let q351 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q341 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q189)) q311
                                      have q352 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q223 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      let q353 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q189
                                      have q354 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q352 (@RankCircuits.Cash.Proof.azl ℝ q4 q353)
                                      have q355 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q354 q314 (@RankCircuits.Cash.Proof.azr ℝ q4 q353)
                                      have q356 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q220 q205 q187 q29 (@RankCircuits.Cash.Proof.aj ℝ q4 q341 q311) q355
                                      have q357 := @RankCircuits.Cash.L.weaken ℝ _ q28 1 3 rfl (RankCircuits.Cash.L.refute _ _ q47)
                                      have q358 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q223 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q359 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q189 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q360 := @RankCircuits.Cash.Proof.both ℝ _ q341 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q189) (RankCircuits.Cash.Proof.leaf
                                        ⟨0, 1, 0⟩ q223) q353 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q358 q359 q74
                                      have q361 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q360 q322 q74
                                      have q363 := fun (q350 : RankCircuits.Cash.L.D q351 3) => RankCircuits.Cash.L.orClash _ _ _ _ q356 q357 (RankCircuits.Cash.L.negD _ _ _ q361 q350)
                                      have q364 := @RankCircuits.Cash.L.unpackD ℝ q4 q351 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q363)
                                      have q365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q206) rfl
                                      have q366 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q189) rfl
                                      let q367 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q189
                                      have q368 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q345 q366 (@RankCircuits.Cash.Proof.aj ℝ q4 q347 q367)
                                      let q369 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q206
                                      have q370 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q347 q367) q369
                                      have q371 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q368 q365 q370
                                      have q372 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q223 (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (⟨0, 16, 0⟩) rfl
                                      let q373 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q223
                                      have q374 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q372 (@RankCircuits.Cash.Proof.aj ℝ q4 q373 q367)
                                      let q375 := RankCircuits.Cash.Proof.node q373 q367
                                      have q376 := @RankCircuits.Cash.Proof.aj ℝ q4 q375 (RankCircuits.Cash.Proof.node q348 q369)
                                      have q377 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q374 (@RankCircuits.Cash.Proof.aj ℝ q4 q348 q369) q376
                                      have q378 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q344 q349) (RankCircuits.Cash.Proof.heqMul _ _ _ q364 q371) q377
                                      have q379 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q206 (⟨0, 4, 0⟩) (⟨0, 8, 0⟩) (⟨0, 12, 0⟩) rfl
                                      let q380 := RankCircuits.Cash.Proof.leaf ⟨0, 12, 0⟩ q206
                                      have q381 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q379 (@RankCircuits.Cash.Proof.aj ℝ q4 q348 q380)
                                      let q382 := RankCircuits.Cash.Proof.node q331 q375
                                      let q383 := RankCircuits.Cash.Proof.node q348 q380
                                      have q384 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q331 q375) q381 (@RankCircuits.Cash.Proof.aj ℝ q4 q382 q383)
                                      have q385 := @RankCircuits.Cash.Proof.aj ℝ q4 q334 (RankCircuits.Cash.Proof.node q382 q383)
                                      have q386 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q384 q385
                                      have q387 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q327 q336) q378 q386
                                      have q388 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q226 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      let q389 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 24 RankCircuits.Cash.Proof.eps)
                                      have q390 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q389
                                      have q391 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q226 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      let q392 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q389) 1 RankCircuits.Cash.Proof.eps
                                      let q393 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q392
                                      have q394 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q391 (@RankCircuits.Cash.Proof.azl ℝ q4 q393)
                                      have q395 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q222 q390 q117 q388 q394
                                      have q396 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q392 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q397 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q391 q396 q74
                                      have q398 := RankCircuits.Cash.L.negD _ _ 4 q397 (RankCircuits.Cash.L.packD _ _ q395)
                                      have q399 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q226) rfl
                                      have q400 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q392) rfl
                                      let q401 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q392
                                      have q402 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q399 q400 (@RankCircuits.Cash.Proof.aj ℝ q4 q227 q401)
                                      have q403 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q82 q402 q398
                                      have q404 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q227 q401) RankCircuits.Cash.Proof.Kind.eq q403
                                      have q405 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q226) rfl
                                      have q406 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q392) rfl
                                      let q407 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q226
                                      have q408 := @RankCircuits.Cash.Proof.aj ℝ q4 q407 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q392)
                                      have q409 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q405 q406 q408
                                      let q411 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q393 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q238)) q311
                                      have q412 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q392 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      let q413 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q238
                                      have q414 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q412 (@RankCircuits.Cash.Proof.azl ℝ q4 q413)
                                      have q415 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q414 q314 (@RankCircuits.Cash.Proof.azr ℝ q4 q413)
                                      have q416 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q390 q205 q237 q121 (@RankCircuits.Cash.Proof.aj ℝ q4 q393 q311) q415
                                      have q421 := fun (q419 : RankCircuits.Cash.L.D q221 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q118 _ _ _ (RankCircuits.Cash.L.refute _ _ q45) (RankCircuits.Cash.L.refute _ _ q45) q419 rfl
                                      have q423 := fun (q418 : RankCircuits.Cash.L.D q389 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q117 _ _ _ (RankCircuits.Cash.L.refute _ _ q421) (RankCircuits.Cash.L.refute _ _ q421) q418 rfl
                                      have q425 := fun (q417 : RankCircuits.Cash.L.D q236 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q121 _ 1 _ (RankCircuits.Cash.L.refute _ _ q423) (RankCircuits.Cash.L.packD _ _ q39) q417 rfl
                                      have q426 := @RankCircuits.Cash.L.weaken ℝ _ q236 1 3 rfl (RankCircuits.Cash.L.refute _ _ q425)
                                      have q427 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q238 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q428 := @RankCircuits.Cash.Proof.both ℝ _ q393 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q238) (RankCircuits.Cash.Proof.leaf
                                        ⟨0, 1, 0⟩ q392) q413 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q396 q427 q74
                                      have q429 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q428 q322 q74
                                      have q431 := fun (q410 : RankCircuits.Cash.L.D q411 3) => RankCircuits.Cash.L.orClash _ _ _ _ q416 q426 (RankCircuits.Cash.L.negD _ _ _ q429 q410)
                                      have q432 := @RankCircuits.Cash.L.unpackD ℝ q4 q411 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q431)
                                      have q433 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q206) rfl
                                      have q434 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q392) rfl
                                      have q435 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q238) rfl
                                      let q436 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q392
                                      let q437 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q238
                                      have q438 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q434 q435 (@RankCircuits.Cash.Proof.aj ℝ q4 q436 q437)
                                      let q439 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q206
                                      have q440 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q436 q437) q439
                                      have q441 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q438 q433 q440
                                      have q442 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q392 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                      have q443 := @RankCircuits.Cash.Proof.right0 ℝ _ q436 q437 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q392) RankCircuits.Cash.Proof.z q437 q442 (@RankCircuits.Cash.Proof.azl ℝ q4 q437)
                                      have q444 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q443 (@RankCircuits.Cash.Proof.aj ℝ q4 q437 q439)
                                      have q445 := @RankCircuits.Cash.Proof.aj ℝ q4 q407 (RankCircuits.Cash.Proof.node q437 q439)
                                      have q446 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q444 q445
                                      have q447 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q404 q409) (RankCircuits.Cash.Proof.heqMul _ _ _ q432 q441) q446
                                      let q449 := RankCircuits.Cash.Proof.node q210 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q338) q311)
                                      have q450 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q209 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      let q451 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q338
                                      have q452 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q314 (@RankCircuits.Cash.Proof.azr ℝ q4 q451)
                                      have q453 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q450 q452 (@RankCircuits.Cash.Proof.azl ℝ q4 q451)
                                      have q454 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q202 q205 q337 q35 (@RankCircuits.Cash.Proof.aj ℝ q4 q210 q311) q453
                                      have q455 := @RankCircuits.Cash.L.weaken ℝ _ q34 1 3 rfl (RankCircuits.Cash.L.refute _ _ q43)
                                      have q456 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q209 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q457 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q338 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q458 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q338) q311 q451 (RankCircuits.Cash.Proof.leaf
                                        ⟨0, 1, 0⟩ q206) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q457 q322 q74
                                      have q459 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q456 q458 q74
                                      have q461 := fun (q448 : RankCircuits.Cash.L.D q449 3) => RankCircuits.Cash.L.orClash _ _ _ _ q454 q455 (RankCircuits.Cash.L.negD _ _ _ q459 q448)
                                      have q462 := @RankCircuits.Cash.L.unpackD ℝ q4 q449 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q461)
                                      have q463 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q209) rfl
                                      have q464 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q338) rfl
                                      have q465 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q206) rfl
                                      let q466 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q338
                                      let q467 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q206
                                      have q468 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q464 q465 (@RankCircuits.Cash.Proof.aj ℝ q4 q466 q467)
                                      let q469 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q209
                                      have q470 := @RankCircuits.Cash.Proof.aj ℝ q4 q469 (RankCircuits.Cash.Proof.node q466 q467)
                                      have q471 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q463 q468 q470
                                      have q472 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q206 (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                                      let q473 := RankCircuits.Cash.Proof.node q437 q466
                                      let q474 := RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ q206
                                      have q475 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q437 q466) q472 (@RankCircuits.Cash.Proof.aj ℝ q4 q473 q474)
                                      have q476 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q469 q407) (RankCircuits.Cash.Proof.node q473 q474)
                                      have q477 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q407 q469) q475 q476
                                      have q478 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q447 (RankCircuits.Cash.Proof.heqMul _ _ _ q462 q471) q477
                                      have q479 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 248775⟩) rfl
                                      have q480 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                      have q481 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
                                      have q482 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨15625, 0, 0⟩) rfl
                                      have q483 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      have q484 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q483 rfl
                                      have q485 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      have q486 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q485 (@Eq.refl Bool true)
                                      have q487 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                      have q488 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q489 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q487 q488
                                      have q490 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q88 q480 q481 q482 q484 q486 q489 (@Eq.refl Bool true)
                                      have q491 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨17857, 0, 0⟩) (⟨0, 17857, 0⟩) rfl
                                      have q492 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q487 q491 q74
                                      have q493 := RankCircuits.Cash.L.negD _ _ 1 q492 (RankCircuits.Cash.L.packD _ _ q490)
                                      have q494 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 248775⟩) (⟨1, 0, 0⟩) q93 rfl
                                      have q495 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      have q496 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 17857, 0⟩) (⟨1, 0, 248775⟩) (⟨0, 17857, 248775⟩) q495 (@Eq.refl Bool true)
                                      have q497 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q498 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q494 q496 q497
                                      have q499 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q479 q498 q493
                                      have q500 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 17857, 248775⟩) (⟨17857, 0, 248775⟩) rfl
                                      have q501 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q144 q500 q74
                                      have q502 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q501 q499)
                                      have q503 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨9951040, 0, 17856⟩) rfl
                                      have q504 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨9951040, 0, 17856⟩) (⟨0, 9951040, 17856⟩) q93 rfl
                                      have q505 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 248775⟩) (⟨9951040, 0, 17856⟩) (⟨40, 0, 0⟩) q495 rfl
                                      have q506 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 9951040, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q507 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q504 q505 q506
                                      have q508 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q502 q503 q507
                                      have q510 := @RankCircuits.Cash.L.linkOne ℝ q4 RankCircuits.Cash.L.Rules.realLaw
                                      have q511 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨8, 0, 0⟩) rfl
                                      have q512 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q16 rfl
                                      have q513 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                      have q514 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl
                                      have q515 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q16 rfl
                                      have q516 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                      have q517 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q16 rfl
                                      have q518 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q519 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q88 q88 q481 q481 q517 q518
                                      have q520 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q519 q88 q514 q481 q515 q516
                                      have q521 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q520 q520 q511 q511 q512 q513
                                      have q522 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨64, 0, 0⟩) rfl
                                      have q523 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q16 rfl
                                      have q524 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q521 q480 q522 q482 q523 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q525 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999⟩) rfl
                                      have q526 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000000, 0, 0⟩) rfl
                                      have q527 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                                      have q528 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                      have q529 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q530 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q528 q529 q74
                                      have q531 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q510 q524 q525 q526 q527 q530
                                      have q532 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                      have q533 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q204 (RankCircuits.Cash.Proof.leaf
                                        ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q204 q532 (@RankCircuits.Cash.Proof.azl ℝ q4 q204)
                                      have q534 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q16 rfl
                                      have q535 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                      have q536 := RankCircuits.Cash.L.posScaleD _ _ _ _ q525 q534 q535
                                      have q537 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                      have q538 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q16 rfl
                                      have q539 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 1000000) q538
                                      have q540 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q539 q534
                                      have q541 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 1 1000000) q540
                                      have q542 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q203 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q543 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q542
                                      have q544 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q203)
                                      have q545 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q541 q543 q544
                                      have q546 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q545 (And.right (ssmall e))
                                      have q547 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q203) rfl
                                      have q548 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q527 q547 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q549 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q526 q548 (RankCircuits.Cash.L.packD _ _ q546)
                                      have q550 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q203 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                      have q551 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q150 q550 q74
                                      have q552 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q16 rfl
                                      have q553 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q203) rfl
                                      have q554 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q204
                                      have q555 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q552 q553 q554
                                      have q556 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q525 q555 (RankCircuits.Cash.L.negD _ _ _ q551 q549)
                                      have q557 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨6, 0, 0⟩) rfl
                                      have q558 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q93 rfl
                                      have q559 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q206) rfl
                                      have q560 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) q495 rfl
                                      have q561 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q311
                                      have q562 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q560 q559 q561
                                      have q563 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q311)
                                      have q564 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q558 q562 q563
                                      have q566 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                      have q567 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q568 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q567 (@RankCircuits.Cash.Proof.azl ℝ q4 q311)
                                      have q569 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q566 q568 (@RankCircuits.Cash.Proof.azl ℝ q4 q311)
                                      have q571 := fun (q509 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q206))) 1) =>
                                        have q565 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q557 q564 q509 :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q205 q531 q533 q569 1 _ _ _ (RankCircuits.Cash.L.packD _ _ q39) q536 q556 q565
                                                                                                                  (@Eq.refl Bool true) :)
                                      have q572 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q206 (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
                                      have q573 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
                                      have q574 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q573 q572 q74
                                      have q575 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q144 q574 q74
                                      have q576 := RankCircuits.Cash.L.negD _ _ _ q575 (RankCircuits.Cash.L.refute _ _ q571)
                                      have q577 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ q206))) RankCircuits.Cash.Proof.Kind.ge q576
                                      have q578 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨240, 0, 0⟩) rfl
                                      have q579 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨240, 0, 0⟩) (⟨0, 240, 0⟩) q93 rfl
                                      have q580 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨240, 0, 0⟩) (⟨0, 40, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q206) rfl
                                      have q581 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨240, 0, 0⟩) (⟨0, 40, 0⟩) q495 rfl
                                      let q582 := RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ q206
                                      have q583 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q582
                                      have q584 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q581 q580 q583
                                      have q585 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q582)
                                      have q586 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q579 q584 q585
                                      have q587 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q577 q578 q586
                                      have q588 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 9951040, 17856⟩) (⟨0, 240, 0⟩) (⟨0, 14236720, 17856⟩) rfl
                                      have q589 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) rfl
                                      have q590 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q589 (@RankCircuits.Cash.Proof.azl ℝ q4 q582)
                                      have q591 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 14236720, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q582
                                      have q592 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q588 q590 q591
                                      have q593 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q508 q587 q592
                                      have q594 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q270 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q595 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q270 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      let q596 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                      have q597 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q595 (@RankCircuits.Cash.Proof.azl ℝ q4 q596)
                                      have q598 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q266 q14 q17 q594 q597
                                      have q599 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q600 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q595 q599 q74
                                      have q601 := RankCircuits.Cash.L.negD _ _ 4 q600 (RankCircuits.Cash.L.packD _ _ q598)
                                      have q602 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q270) rfl
                                      have q603 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q11) rfl
                                      let q604 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q11
                                      have q605 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q602 q603 (@RankCircuits.Cash.Proof.aj ℝ q4 q271 q604)
                                      have q606 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q82 q605 q601
                                      have q607 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q271 q604) RankCircuits.Cash.Proof.Kind.eq q606
                                      have q608 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q270) rfl
                                      have q609 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q11) rfl
                                      let q610 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q270
                                      have q611 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q608 q609 (@RankCircuits.Cash.Proof.aj ℝ q4 q610 q596)
                                      have q612 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q593 (RankCircuits.Cash.Proof.heqMul _ _ _ q607 q611) (@RankCircuits.Cash.Proof.both ℝ _ _ q582 q610 q596 _ _ _
                                        (@RankCircuits.Cash.Proof.aj ℝ _ _ q610) (@RankCircuits.Cash.Proof.aj ℝ _ q582 q596) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                      let q613 := RankCircuits.Cash.Proof.node q407 q610
                                      have q614 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q407 q610) (@RankCircuits.Cash.Proof.aj ℝ q4 q469 q613)
                                      let q615 := RankCircuits.Cash.Proof.node q469 q613
                                      have q616 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 14236720, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q615
                                      have q617 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q614 q616
                                      have q618 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q206 (⟨20, 0, 0⟩) (⟨0, 40, 0⟩) (⟨0, 20, 0⟩) rfl
                                      let q619 := RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ q206
                                      have q620 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q618 (@RankCircuits.Cash.Proof.aj ℝ q4 q619 q596)
                                      let q621 := RankCircuits.Cash.Proof.node q619 q596
                                      have q622 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q620 (@RankCircuits.Cash.Proof.aj ℝ q4 q473 q621)
                                      have q623 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 14236720, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q615) (RankCircuits.Cash.Proof.node q473 q621)
                                      have q624 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q617 q622 q623
                                      have q625 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q478 q612 q624
                                      have q626 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q338 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                      have q627 := @RankCircuits.Cash.Proof.right1 ℝ _ q437 q466 q348 RankCircuits.Cash.Proof.z q437 q626 (@RankCircuits.Cash.Proof.azr ℝ q4 q437)
                                      have q628 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q206 (⟨0, 12, 0⟩) (⟨0, 20, 0⟩) (⟨0, 32, 0⟩) rfl
                                      let q629 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q206
                                      have q630 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q628 (@RankCircuits.Cash.Proof.aj ℝ q4 q629 q596)
                                      let q631 := RankCircuits.Cash.Proof.node q629 q596
                                      have q632 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q627 q630 (@RankCircuits.Cash.Proof.aj ℝ q4 q437 q631)
                                      let q633 := RankCircuits.Cash.Proof.node q437 q631
                                      have q634 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q632 (@RankCircuits.Cash.Proof.aj ℝ q4 q382 q633)
                                      let q635 := RankCircuits.Cash.Proof.node q334 q469
                                      have q636 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q334 q469) (@RankCircuits.Cash.Proof.aj ℝ q4 q635 q613)
                                      let q637 := RankCircuits.Cash.Proof.node q635 q613
                                      have q638 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 14236720, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q637
                                      have q639 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q636 q638
                                      have q640 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 14236720, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q637) (RankCircuits.Cash.Proof.node q382 q633)
                                      have q641 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q639 q634 q640
                                      have q642 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q387 q625 q641
                                      have q643 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q192 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                      have q644 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q209 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                      have q645 := @RankCircuits.Cash.Proof.both ℝ _ q199 q216 q334 q469 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q643 q644 q74
                                      have q646 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q226 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                      have q647 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q270 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                      have q648 := @RankCircuits.Cash.Proof.both ℝ _ q233 q277 q407 q610 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q646 q647 q74
                                      have q649 := @RankCircuits.Cash.Proof.both ℝ _ q282 q299 q635 q613 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q645 q648 q74
                                      have q650 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨14236720, 0, 17856⟩) (⟨0, 14236720, 17856⟩) rfl
                                      have q651 := @RankCircuits.Cash.Proof.left1 ℝ _ q259 (RankCircuits.Cash.Proof.leaf ⟨14236720, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 14236720, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q259 q650 (@RankCircuits.Cash.Proof.azr ℝ q4 q259)
                                      have q652 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q651 q649 (@RankCircuits.Cash.Proof.azr ℝ q4 q259)
                                      have q653 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q267 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                      have q654 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q223 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                      have q655 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q189 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                      have q656 := @RankCircuits.Cash.Proof.both ℝ _ q234 q200 q373 q367 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q654 q655 q74
                                      have q657 := @RankCircuits.Cash.Proof.both ℝ _ q278 q286 q331 q375 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q653 q656 q74
                                      have q658 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q238 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                      have q659 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q206 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                      have q660 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q659 (@RankCircuits.Cash.Proof.azl ℝ q4 q596)
                                      have q661 := @RankCircuits.Cash.Proof.both ℝ _ q247 q217 q437 q631 RankCircuits.Cash.Proof.z q596 q596 q658 q660 (@RankCircuits.Cash.Proof.azl ℝ q4 q596)
                                      have q662 := @RankCircuits.Cash.Proof.both ℝ _ q288 q289 q382 q633 RankCircuits.Cash.Proof.z q596 q596 q657 q661 (@RankCircuits.Cash.Proof.azl ℝ q4 q596)
                                      have q663 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q652 q662 (@RankCircuits.Cash.Proof.aj ℝ q4 q259 q596)
                                      have q666 := fun (q1 : ¬side T i / 2 ≤ q2 ^ 60) => have q71 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q70 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                        have q76 := (RankCircuits.Cash.L.negD _ _ 1 q75 (RankCircuits.Cash.L.packD _ _ q71) :); have q85 := (fun (q3 : RankCircuits.Cash.L.D q12 6) =>
                                        RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q13 q14 q79 q81 _ _ 1 _ q83 (RankCircuits.Cash.L.refute _ _ q55) (RankCircuits.Cash.L.negD _ _ 2 q78 q76) q3 (@Eq.refl Bool true) :);
                                        have q86 := (@RankCircuits.Cash.L.unpackD ℝ q4 q12 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q85) :); have q116 := (fun (q113 : RankCircuits.Cash.L.D q107 6) =>
                                        have q114 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q82 q60 q113 :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q13 q14 q79 q81 _ _ 1 _ q114 (RankCircuits.Cash.L.refute _ _ q55)
                                        (RankCircuits.Cash.L.negD _ _ 2 q78 q76) (@RankCircuits.Cash.L.topD ℝ q4 q12) rfl :) :); have q137 := (fun (q103 : RankCircuits.Cash.L.D q110 2) =>
                                        RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q111 q112 q132 q135 _ _ 5 _ (@RankCircuits.Cash.L.topD ℝ q4 q104) (RankCircuits.Cash.L.refute _ _ q116) (RankCircuits.Cash.L.packD _ _ q130) q103
                                        (@Eq.refl Bool true) :); have q138 := (@RankCircuits.Cash.L.unpackD ℝ q4 q110 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q137) :);
                                        have q180 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q138 q171 q179 :);
                                        have q186 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q102 q180 q185 :); have q251 := (@RankCircuits.Cash.L.weaken ℝ _ q107 1 3 rfl
                                        (RankCircuits.Cash.L.refute _ _ q116) :); have q252 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q82 q60 q251 :); have q254 := (fun (q249 : RankCircuits.Cash.L.D q250 3) =>
                                        RankCircuits.Cash.L.orClash _ _ _ _ (@RankCircuits.Cash.L.prodLinked ℝ _ _ q107 _ q6 q134 _ q8 _ q250 q112 (@RankCircuits.Cash.L.ratio ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.L.linkOne ℝ _ _) q88 q82
                                        (@RankCircuits.Cash.Proof.hpos ℝ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q16 (@Eq.refl Bool true)) q89) q13 q60 (@RankCircuits.Cash.Proof.ajs ℝ _ q134 _)
                                        (@RankCircuits.Cash.Proof.both ℝ _ _ q109 _ q134 q8 _ q8 (@RankCircuits.Cash.Proof.left1 ℝ _ q8 _ _ _ q8 q144 (@RankCircuits.Cash.Proof.azr ℝ q4 q8)) q133
                                        (@RankCircuits.Cash.Proof.azr ℝ q4 q8))) q252 q249 :); have q255 := (@RankCircuits.Cash.L.unpackD ℝ q4 q250 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q254) :);
                                        have q264 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q244 q248) (RankCircuits.Cash.Proof.heqMul _ _ _ q255 q263)
                                        (@RankCircuits.Cash.Proof.left0 ℝ _ q162 q247 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q262 q134 q162 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q162 q134) (@RankCircuits.Cash.Proof.aj ℝ _ q262 _))
                                        (@RankCircuits.Cash.Proof.aj ℝ _ _ q247)) :); have q280 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q264 (RankCircuits.Cash.Proof.heqMul _ _ _ q274 q279)
                                        (@RankCircuits.Cash.Proof.both ℝ _ _ q247 q277 q278 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q262 _ q277 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q277) (@RankCircuits.Cash.Proof.aj ℝ _ q262 _))
                                        (@RankCircuits.Cash.Proof.ajs ℝ _ q247 q278) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q281 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _
                                        (RankCircuits.Cash.Proof.heqMul _ _ _ q230 q235) q280 (@RankCircuits.Cash.Proof.both ℝ _ q233 q234 _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q262 _ q233 _ _
                                        (@RankCircuits.Cash.Proof.aj ℝ _ q233 _) (@RankCircuits.Cash.Proof.aj ℝ _ q262 _)) (@RankCircuits.Cash.Proof.right0 ℝ _ q278 q247 q234 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q234 q278)
                                        (@RankCircuits.Cash.Proof.aj ℝ _ _ q247)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                        have q294 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q219 q281 q293 :);
                                        have q309 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q186 q294 q308 :);
                                        have q664 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q309 q642 q663 :);
                                        have q665 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q86 q664 (@RankCircuits.Cash.Proof.both ℝ _ q8 _ q259 q596 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q7 _ _
                                        (@Eq.refl Bool true)) q80 q74) :); (RankCircuits.Cash.Proof.hfalse q665 :)
                                      exact Classical.byContradiction q666))

end Target
end Huge
end OAI.NumberTheory.EllipticRank.Apex
