-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Housing.Ratio

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

variable {a x y z w : ℝ}

namespace Close

theorem coarse (h : Close a x y) (ha : a ≤ 1/2) :
    y/2 ≤ x ∧ x ≤ 2*y := by
  have := (h.down.widen ha).lower
  have := (h.up.widen ha).lower
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1
                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      have q5 := fun (q1 : ¬y / 2 ≤ x) => have q3 : (x : ℝ) < (y / 2) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination qi1 + q3 : (0 : ℝ) < 0) :)
                      exact Classical.byContradiction q5)
                   | (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      have q5 := fun (q1 : ¬x ≤ 2 * y) => have q3 : ((2 * y) : ℝ) < x := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination this + (1 / 2) * q3 : (0 : ℝ) < 0) :)
                      exact Classical.byContradiction q5))

theorem div_left (h : Close a x y) (hz : 0 ≤ z) : Close a (z/x) (z/y) := by
  simp only [div_eq_mul_inv]
  exact h.inv.mul_left hz

theorem div_right (h : Close a x y) (hz : 0 ≤ z) : Close a (x/z) (y/z) := by
  simp only [div_eq_mul_inv]
  exact h.mul_right (inv_nonneg.mpr hz)

theorem floor (hx : 0 ≤ x) (ha : a ≤ 1) (h : 1 ≤ a/2*x) : Close a (⌊x⌋₊ : ℝ) x := by
  apply of_abs hx (by (set_option backward.isDefEq.respectTransparency false in
                       have q4 := fun (q1 : ¬0 ≤ a) => have q2 : (a : ℝ) < 0 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (sub_pos.mpr q2)) (sub_nonneg.mpr hx)) + 2 * h : (0 : ℝ) < 0) :)
                       exact Classical.byContradiction q4)) ha
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Nat.cast ⌊x⌋₊ - x
   let q3 := |q2|
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q7 := RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps
   have q8 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 x) q8
   have q10 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.realNFloor x) (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castIntToNat ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _))) q9
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   let q11 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q13 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q12
   let q14 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7
   let q15 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   let q16 := RankCircuits.Cash.Proof.node q15 q14
   let q17 : ℝ := RankCircuits.Cash.Proof.pre (max (Int.cast ⌊x⌋) 0) 1 RankCircuits.Cash.Proof.eps
   let q18 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17
   have q19 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q14 q15) (@RankCircuits.Cash.Proof.aj ℝ q6 q16 q18)
   have q20 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q10 q13 q19
   have q22 := fun (q5 : |q2| = q2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q20 q5
   have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q26 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
   let q27 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17
   have q28 := @RankCircuits.Cash.Proof.both ℝ _ q14 q18 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q27 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q24 q25 q26
   have q29 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q15
   let q30 := RankCircuits.Cash.Proof.node q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
   have q31 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q29 (@RankCircuits.Cash.Proof.aj ℝ q6 q30 q27)
   have q32 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q10 q28) q13 q31
   have q34 := fun (q23 : |q2| = -q2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q32 q23
   have q35 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q6 q2)
   have q37 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (max (Int.cast ⌊x⌋) 0)
   have q38 := Eq.trans (@RankCircuits.Cash.Rules.castIntToNat ℝ q6 ⌊x⌋) q37
   have q39 := Eq.trans (RankCircuits.Cash.Rules.realNFloor x) q38
   have q40 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q27
   have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 x) (RankCircuits.Cash.Proof.normNeg _ _ _ q39 q25) q40
   have q42 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q41 (Nat.floor_le hx)
   have q43 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl
   have q44 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
   have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q44 rfl
   have q46 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 2) q45
   have q47 := @RankCircuits.Cash.Proof.epsR ℝ q6 (RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps)
   have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q47 rfl
   have q49 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 a) q46 q48
   have q50 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 a 2) q49
   have q51 := RankCircuits.Cash.Proof.preL a _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q7)
   have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q51 rfl
   have q53 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q50 (@RankCircuits.Cash.Proof.normAtom ℝ q6 x) q52
   have q54 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q55 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q54
   have q56 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q53 q55 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q57 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q56 h
   have q58 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q43 q57 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q54 (@RankCircuits.Cash.Proof.azl ℝ _ _))
   have q59 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre a 1 q7) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q60 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre a 1 q7))
   have q61 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q53 q59) q60
   have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q66 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q8 q65 q26
   have q70 := Eq.trans (RankCircuits.Cash.Rules.realNFloor x) q38
   have q71 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q72 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q71 q8 q26
   have q73 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ x _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 x) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q54)
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) q72
   have q74 := @RankCircuits.Cash.Proof.ajs ℝ q6 q18 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q14)
   have q75 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q70 q73 q74
   have q76 := @Nat.sub_one_lt_floor _ _ _ Real.instIsStrictOrderedRing _ x
   have q77 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q75 q76
   have q83 := fun (q1 : ¬q3 ≤ a / 2 * x) => have q62 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q61 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q68 := (fun
     (q36 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q16 q18)) => have q63 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q62 q36 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q16 q18 q14 _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ q15 q14 _ _ q14 q12 (@RankCircuits.Cash.Proof.azl ℝ _ q14)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q18) (@RankCircuits.Cash.Proof.aj ℝ _ q14 _)) :);
     have q64 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q58 q63 (@RankCircuits.Cash.Proof.right1 ℝ _ q14 _ _ q18 _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ q18 _ _ q18 q59
     (@RankCircuits.Cash.Proof.azl ℝ _ q18)) (@RankCircuits.Cash.Proof.aj ℝ _ q14 q18)) :); have q67 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q42 q64 q66 :); (RankCircuits.Cash.Proof.hfalse q67 :) :);
     have q81 := (fun (q69 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q30 q27)) => have q78 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q62 q69
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ q30 q27 _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q15 _ _ _ _ q12 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q27) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q79 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q57 q78 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ q27 _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.right0 ℝ _ _ q27 _ _ q27 q59
     (@RankCircuits.Cash.Proof.azl ℝ _ q27)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q27)) :); have q80 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q77 q79 (@RankCircuits.Cash.Proof.both ℝ _ _ q18 _ q27 _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ _ q14 _ _ _ _ _ q54 q24 q26) q25 q26) :); (RankCircuits.Cash.Proof.hfalse q80 :) :); (Or.elim (Or.imp q22 q34 (And.right (And.right q35))) q68 q81 :)
   exact Classical.byContradiction q83)

theorem ceil (hx : 0 ≤ x) (ha : a ≤ 1) (h : 1 ≤ a/2*x) : Close a (⌈x⌉₊ : ℝ) x := by
  apply of_abs hx (by (set_option backward.isDefEq.respectTransparency false in
                       have q4 := fun (q1 : ¬0 ≤ a) => have q2 : (a : ℝ) < 0 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (sub_pos.mpr q2)) (sub_nonneg.mpr hx)) + 2 * h : (0 : ℝ) < 0) :)
                       exact Classical.byContradiction q4)) ha
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Nat.cast ⌈x⌉₊ - x
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q6 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q7 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 x) q6
   have q8 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.realNCeil x) (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castIntToNat ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _))) q7
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q9 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre |q2| 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q10 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (|q2|)) q9
   let q11 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre |q2| 1 RankCircuits.Cash.Proof.eps)
   have q12 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps)) q11
   have q13 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
     (RankCircuits.Cash.Proof.pre (max (Int.cast ⌈x⌉) 0) 1 RankCircuits.Cash.Proof.eps))
   have q14 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q8 q10 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q12 q13)
   have q16 := fun (q4 : |q2| = q2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q14 q4
   have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q19 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
   have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (max (Int.cast ⌈x⌉) 0) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q21 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q18 q20 q19
   have q22 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps)) q11
   have q23 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
     (RankCircuits.Cash.Proof.pre (max (Int.cast ⌈x⌉) 0) 1 RankCircuits.Cash.Proof.eps))
   have q24 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q8 q21) q10 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q22 q23)
   have q26 := fun (q17 : |q2| = -q2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q24 q17
   have q27 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q5 q2)
   have q29 := RankCircuits.Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.realNCeil x) (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castIntToNat ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _))) q20
   have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ x _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 x) (@RankCircuits.Cash.Proof.normOne ℝ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) q29
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q31 := @Nat.ceil_lt_add_one _ _ _ _ _ Real.instIsStrictOrderedRing hx
   have q32 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q30 q31
   have q33 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
   have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q33 rfl
   have q35 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) q34
   have q36 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps)
   have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q36 rfl
   have q38 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 a) q35 q37
   have q39 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 a 2) q38
   have q40 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps)
   have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (RankCircuits.Cash.Proof.preL a _ _ _ 1 q40) rfl
   have q42 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q39 (@RankCircuits.Cash.Proof.normAtom ℝ q5 x) q41
   have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q44 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q43
   have q45 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q42 q44 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q46 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q45 h
   have q47 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre a 1 (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q48 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre |q2| 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre a 1
     (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps)))
   have q49 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (|q2|)) (RankCircuits.Cash.Proof.normNeg _ _ _ q42 q47) q48
   have q56 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.realNCeil x) (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castIntToNat ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _))) q7
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q57 := @Nat.le_ceil ℝ Real.semiring Real.linearOrder FloorRing.toFloorSemiring x
   have q58 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q56 q57
   have q64 := fun (q1 : ¬|q2| ≤ a / 2 * x) => have q50 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q49 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q54 := (fun
     (q28 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
     (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (max (Int.cast ⌈x⌉) 0) 1 RankCircuits.Cash.Proof.eps)))) =>
     have q51 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q50 q28 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q11 _ _ _ _ q9 (@RankCircuits.Cash.Proof.azl ℝ _ _))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q52 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q46 q51 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q47 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q53 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q32 q52 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q43 q6 q19)
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q19) :); (RankCircuits.Cash.Proof.hfalse q53 :) :); have q62 := (fun (q55 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node
     (RankCircuits.Cash.Proof.node q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (max
     (Int.cast ⌈x⌉) 0) 1 RankCircuits.Cash.Proof.eps)))) => have q59 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q50 q55 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q11 _ _ _ _ q9
     (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q60 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _
     (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) q46 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q43 (@RankCircuits.Cash.Proof.azl ℝ _ _))) q59 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q47 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q61 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q58 q60 q21 :);
     (RankCircuits.Cash.Proof.hfalse q61 :) :); (Or.elim (Or.imp q16 q26 (And.right (And.right q27))) q54 q62 :)
   exact Classical.byContradiction q64)

end Close

/-- Syntax for a coarse pair of bounds, e.g. for lcash triggers. -/
scoped notation:max "factor2 " x:max y:max =>
  ((y : ℝ) / 2 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2 * (y : ℝ))

end OAI.NumberTheory.EllipticRank.Housing
