-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Knot

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace ACT.Ink

/-- Extra label and fine subdivision index; the latter picks close knots
in the X and Z boxes (relative coordinates) by coarse subdivisions. -/
abbrev Color (H U V : ℕ) := Fin H × Fin (U*V)

variable {H U V : ℕ}

def swap (w : Fin (U*V)) : Fin (V*U) := Fin.cast (Nat.mul_comm ..) w

variable (c : Color H U V)

def x := (finProdFinEquiv.symm c.2).1
def z := (finProdFinEquiv.symm (swap c.2)).1

/-- Column batch label. Paired with X knot index recovers color. -/
def left : Fin H × Fin V := (c.1,(finProdFinEquiv.symm c.2).2)

/-- Row batch label. Paired with Z knot index recovers color. Determines
score slope by incorporating X knot index into first component. -/
def right : Fin (H+U) × Fin U :=
  (⟨c.1.val + (x c).val,Nat.add_lt_add c.1.isLt (x c).isLt⟩,
    (finProdFinEquiv.symm (swap c.2)).2)

lemma fine {r : ℝ} (hr : 0 < r) (w : Fin (U*V)) :
    |knot r (finProdFinEquiv.symm w).1 - knot r w| ≤ r/U/2 := by
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective w
  rw [Equiv.symm_apply_apply]
  simp [knot,finProdFinEquiv]
  have hu : 0 < (U:ℝ) := by (set_option backward.isDefEq.respectTransparency false in
                             let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                             have q3 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast U)
                             have q4 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast U) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q5 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast U) 1 RankCircuits.Cash.Proof.eps))
                             have q6 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q3 q4) q5
                             have q8 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                             have q9 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast i.val)
                             have q10 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q9 (@RankCircuits.Cash.Proof.normOne ℝ q2) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                             have q11 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast i.val) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q13 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                             have q14 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q11 q12 q13
                             have q15 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast i.val) RankCircuits.Cash.Proof.eps) _ _ q10 q14
                             have q16 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast U) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node
                               (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast i.val) 1 RankCircuits.Cash.Proof.eps)))
                             have q17 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q3 q15 q16
                             have q18 := @RankCircuits.Cash.Proof.sendGap ℝ q2 ℕ (RankCircuits.Cash.embeddingNat ℝ) i.val U rfl (@Fin.isLt U i)
                             have q19 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q8 (RankCircuits.Cash.Proof.certify _ _ _ _ q17 q18) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q11
                               (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                             have q20 := And.left (@RankCircuits.Cash.Rules.fin_bound ℝ q2 U i)
                             have q21 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ q9 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                               (@RankCircuits.Cash.Proof.normZero ℝ q2) q13) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q20
                             have q22 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q19 q21 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                               (@RankCircuits.Cash.Proof.azl ℝ _ _))
                             have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast U) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q25 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast U))) => have q7 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q6 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                               have q24 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q7 q22 q23 :); (RankCircuits.Cash.Proof.hfalse q24 :)
                             exact Classical.byContradiction q25)
  have hv : 0 < (V:ℝ) := by (set_option backward.isDefEq.respectTransparency false in
                             let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                             have q3 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast V)
                             have q4 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast V) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q5 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast V) 1 RankCircuits.Cash.Proof.eps))
                             have q6 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q3 q4) q5
                             have q8 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                             have q9 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast j.val)
                             have q10 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q9 (@RankCircuits.Cash.Proof.normOne ℝ q2) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                             have q11 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast j.val) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q13 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                             have q14 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q11 q12 q13
                             have q15 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast j.val) RankCircuits.Cash.Proof.eps) _ _ q10 q14
                             have q16 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast V) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node
                               (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast j.val) 1 RankCircuits.Cash.Proof.eps)))
                             have q17 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q3 q15 q16
                             have q18 := @RankCircuits.Cash.Proof.sendGap ℝ q2 ℕ (RankCircuits.Cash.embeddingNat ℝ) j.val V rfl (@Fin.isLt V j)
                             have q19 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q8 (RankCircuits.Cash.Proof.certify _ _ _ _ q17 q18) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q11
                               (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                             have q20 := And.left (@RankCircuits.Cash.Rules.fin_bound ℝ q2 V j)
                             have q21 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ q9 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                               (@RankCircuits.Cash.Proof.normZero ℝ q2) q13) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q20
                             have q22 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q19 q21 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                               (@RankCircuits.Cash.Proof.azl ℝ _ _))
                             have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast V) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q25 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast V))) => have q7 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q6 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                               have q24 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q7 q22 q23 :); (RankCircuits.Cash.Proof.hfalse q24 :)
                             exact Classical.byContradiction q25)
  rw [abs_le]
  constructor <;> field_simp <;> (first
                                  | (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                     have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast V)
                                     have q5 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast V) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q6 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast i.val)
                                     have q7 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast i.val) 1 RankCircuits.Cash.Proof.eps)
                                     have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q7 rfl
                                     have q9 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 2) q6 q8
                                     have q10 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast i.val) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                       ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                     have q11 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q9 (@RankCircuits.Cash.Proof.normOne ℝ q3) q10
                                     have q12 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast V) 1 RankCircuits.Cash.Proof.eps)
                                     have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                                     have q14 := RankCircuits.Cash.Proof.preL (Nat.cast i.val) _ _ _ 1 q12
                                     have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q14 rfl
                                     have q16 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast V) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩
                                       (RankCircuits.Cash.Proof.pre (Nat.cast i.val) 1 (RankCircuits.Cash.Proof.pre (Nat.cast V) 1 RankCircuits.Cash.Proof.eps)))
                                     have q17 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q13 q15 q16
                                     have q18 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q11 q4 q17
                                     have q19 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast j.val)
                                     have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                                     have q21 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q6 q4 q20
                                     have q22 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast j.val) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                       (RankCircuits.Cash.Proof.pre (Nat.cast i.val) 1 (RankCircuits.Cash.Proof.pre (Nat.cast V) 1 RankCircuits.Cash.Proof.eps)))
                                     have q23 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q19 q21 q22
                                     have q24 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast j.val) 1 RankCircuits.Cash.Proof.eps)
                                     have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q24 rfl
                                     have q26 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast i.val) 1 (RankCircuits.Cash.Proof.pre (Nat.cast V) 1 RankCircuits.Cash.Proof.eps))
                                     have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q26 (@Eq.refl Bool true)
                                     have q28 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast j.val) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩
                                       (RankCircuits.Cash.Proof.pre (Nat.cast i.val) 1 (RankCircuits.Cash.Proof.pre (Nat.cast V) 1 RankCircuits.Cash.Proof.eps)))
                                     have q29 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q25 q27 q28
                                     have q30 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 2) q23 q29
                                     have q31 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q30 (@RankCircuits.Cash.Proof.normOne ℝ q3) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     have q32 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                     have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q34 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast j.val) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                     have q35 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q33 q34 q32
                                     have q36 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast i.val) 1 (RankCircuits.Cash.Proof.pre (Nat.cast V) 1 RankCircuits.Cash.Proof.eps)) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                     have q37 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q35 q36 q32
                                     have q38 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q18 (RankCircuits.Cash.Proof.normNeg _ _ _ q31 q37) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) q36
                                       (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                     have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast j.val) 1 RankCircuits.Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q41 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q39 q40 q32
                                     have q42 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q41 q5 q32
                                     have q43 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast V) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                     have q44 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩
                                       (RankCircuits.Cash.Proof.pre (Nat.cast j.val) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast V) 1 RankCircuits.Cash.Proof.eps))
                                     have q45 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q4 q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q38 q42) (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q43 q44)
                                     have q47 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl
                                     have q48 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q19 (@RankCircuits.Cash.Proof.normOne ℝ q3) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                     have q49 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast j.val) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q50 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q33 q49 q32
                                     have q51 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast j.val) RankCircuits.Cash.Proof.eps) _ _ q48 q50
                                     have q52 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast V) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node
                                       (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast j.val) 1 RankCircuits.Cash.Proof.eps)))
                                     have q53 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q4 q51 q52
                                     have q54 := @RankCircuits.Cash.Proof.sendGap ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) j.val V rfl (@Fin.isLt V j)
                                     have q55 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl
                                     have q56 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast V) 1 RankCircuits.Cash.Proof.eps)
                                     have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q56 rfl
                                     have q58 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                     have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q58 rfl
                                     have q60 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast j.val) 1 RankCircuits.Cash.Proof.eps)
                                     have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q60 rfl
                                     have q62 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q59 q61 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                     have q63 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩
                                       (RankCircuits.Cash.Proof.pre (Nat.cast j.val) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast V) 1 RankCircuits.Cash.Proof.eps))
                                     have q64 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q62 q57 q63
                                     have q65 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q53 q54) q55 q64
                                     have q66 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q67 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre
                                       (Nat.cast j.val) 1 RankCircuits.Cash.Proof.eps))
                                     have q68 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩
                                       (RankCircuits.Cash.Proof.pre (Nat.cast j.val) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast V) 1 RankCircuits.Cash.Proof.eps))
                                     have q69 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q66 q67) q68
                                     have q70 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q47 q65 q69
                                     have q72 := fun (q1 : @Not (@LE.le ℝ _ (-Nat.cast V) ((2 * Nat.cast i.val + 1) * Nat.cast V - (2 * (Nat.cast j.val + Nat.cast i.val * Nat.cast V) + 1)))) =>
                                       have q46 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q45 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                       have q71 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q46 q70 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q35 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _
                                       (@Eq.refl Bool true)) q32) :); (RankCircuits.Cash.Proof.hfalse q71 :)
                                     exact Classical.byContradiction q72)
                                  | (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := @RankCircuits.Cash.Rules.fin_bound ℝ ({ f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }) V j
                                     have q6 := fun (q1 : @Not (@LE.le ℝ _ ((Nat.cast i.val * 2 + 1) * Nat.cast V - (2 * (Nat.cast j.val + Nat.cast i.val * Nat.cast V) + 1)) (Nat.cast V))) =>
                                       have q3 : (0 : ℝ) ≤ (Nat.cast j.val) := ((And.left q2) :);
                                       have q4 : ((Nat.cast V) : ℝ) < ((Nat.cast i.val * 2 + 1) * Nat.cast V - (2 * (Nat.cast j.val + Nat.cast i.val * Nat.cast V) + 1)) := ((not_le.mp q1) :);
                                       (lt_irrefl _ (by linear_combination q3 + (1 / 2) * q4 : (0 : ℝ) < 0) :)
                                     exact Classical.byContradiction q6))

lemma close {r : ℝ} (hr : 0 < r) :
    |knot r (x c) - knot r (z c)| ≤ r/U/2 + r/V/2 := by
  have h := fine hr (swap c.2)
  rw [show knot r (swap c.2) = knot r c.2 by simp [knot,swap,mul_comm]] at h
  exact (abs_sub_le _ (knot r c.2) _).trans (add_le_add (fine hr _) ((abs_sub_comm ..).trans_le h))

variable (r : ℝ)

def slope := 2 * (knot r (x c) + c.1.val * (r/U))
def fee := knot r (x c) ^ 2
def score (p : ℝ) := slope c r * p - fee c r

variable {r c} {d : Color H U V}

lemma slope_eq (e : right c = right d) : slope c r = slope d r := by
  have repr (a : Color H U V) :
      slope a r = 2 * (((right a).1.val + 1/2) * (r/U) - r/2) := by
    simp [slope,knot,right]
    ring
  rw [repr,repr,e]

lemma left_ext (e : left c = left d) (w : x c = x d) : c = d :=
  Prod.ext (by have h := congrArg Prod.fst e; exact h)
    (finProdFinEquiv.symm.injective (Prod.ext w (by have h := congrArg Prod.snd e; exact h)))

lemma right_ext (e : right c = right d) (w : z c = z d) : c = d := by
  have t : swap c.2 = swap d.2 :=
    finProdFinEquiv.symm.injective (Prod.ext w (by have h := congrArg Prod.snd e; exact h))
  have u : c.2 = d.2 := Fin.ext (show (swap c.2).val = (swap d.2).val by rw [t])
  have v := congrArg (fun p => p.1.val) e
  dsimp [right,x] at v
  rw [u] at v
  exact Prod.ext (Fin.ext (Nat.add_right_cancel v)) u

/-- With left label fixed the score detects the color by nearest X knot. -/
lemma select {p : ℝ} (e : left c = left d) (hp : |p - knot r (x c)| < r/U/2) :
    score d r p ≤ score c r p ∧
    (score d r p = score c r p → c = d) := by
  have repr (a : Color H U V) :
      score a r p = tangent (knot r (x a)) p + 2 * (left a).1.val * (r/U) * p := by
    dsimp [score,tangent,fee,slope,left]
    ring
  rw [repr,repr,e,add_le_add_iff_right,add_left_inj]
  exact (tangent_knot hp (x d)).imp_right fun f h => left_ext e (f h)

end ACT.Ink
end OAI.NumberTheory.EllipticRank.Apex
