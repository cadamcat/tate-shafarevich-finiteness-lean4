-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Grid
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Ink
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Rect

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace ACT.Grid
variable {G : Grouping A} {s : Spec ι} {B : Block G}
variable (L : Grid s B)

/-- Palette color jointly over mutable axes. -/
abbrev Key := Square s L.H (L.U*L.V)

def wx : Mom ι := fun k => L.r * (if k ∈ s.axes then B.w k / L.U else B.w k)
def wy : Mom ι := fun k => B.t * L.wx k
def wz : Mom ι := fun k => (1+B.t)*L.wx k

variable (a : L.Key)

def dx : Mom ι := fun k => if h : k ∈ s.axes then
  knot (B.w k) (Ink.x (a ⟨k,h⟩)) else 0

def dz : Mom ι := fun k => if h : k ∈ s.axes then
  knot (B.w k) (Ink.z (a ⟨k,h⟩)) else 0

def X (j : B.J) := rect (B.C j + L.dx a) L.wx
def Y := rect (B.D + L.dz a - L.dx a) L.wy
def Z (j : B.J) := rect (B.C j + B.D + L.dz a) L.wz

variable {L a} {j : B.J} {p q : Mom ι}

/-- All matching sums land. Further, `x_pin`, `z_pin` give strict nearest
knot conditions, and `z_interior` ensures strictness for Z coverage. -/
lemma add (hp : p ∈ L.X a j) (hq : q ∈ L.Y a) : p+q ∈ L.Z a j := by
  intro k
  have h := hp k
  have h' := hq k
  simp only [Pi.add_apply,Pi.sub_apply,wy,wz,abs_le] at h h' ⊢
  constructor <;> linarith

namespace Good

variable (g : L.Good)
include g

lemma facts (k) :
    0 < s.P ∧ s.P ≤ L.V ∧ (1+B.t)*L.V ≤ L.U ∧
    0 < B.t ∧ 0 < L.r ∧ L.r < 1 ∧ 0 < B.w k :=
  ⟨g.spec.P_pos,g.v,g.u,g.block.t_pos,g.r_pos,g.r_lt,g.block.w_pos k⟩

lemma wx_pos (k) : 0 < L.wx k := by unfold wx; split <;> (first
                                                          | (set_option backward.isDefEq.respectTransparency false in
                                                             rename_i qi1 _
                                                             let q2 : ℝ := Nat.cast L.U
                                                             let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                             have q4 := @RankCircuits.Cash.Rules.div_rule ℝ q3 (B.w k) q2
                                                             have q5 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre q2⁻¹ 1 RankCircuits.Cash.Proof.eps)
                                                             have q6 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL (B.w k) _ _ _ 1 q5) rfl
                                                             have q7 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (B.w k)) (@RankCircuits.Cash.Proof.normAtom ℝ q3 (q2⁻¹)) q6
                                                             have q8 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (B.w k) 1 (RankCircuits.Cash.Proof.pre q2⁻¹ 1 RankCircuits.Cash.Proof.eps))
                                                             have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL L.r _ _ _ 1 q8) (@Eq.refl Bool true)
                                                             have q10 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 L.r) (Eq.trans q4 q7) q9
                                                             have q11 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre L.r 1 (RankCircuits.Cash.Proof.pre (B.w k) 1
                                                               (RankCircuits.Cash.Proof.pre q2⁻¹ 1 RankCircuits.Cash.Proof.eps))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q12 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q10 q11) (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                                             have q14 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                                             have q15 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q14
                                                             have q16 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre L.r 1 RankCircuits.Cash.Proof.eps))
                                                             have q17 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 L.r) q15 q16
                                                             have q18 := And.right (And.right (And.right (And.right (facts g k))))
                                                             have q19 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q17 (And.left q18)
                                                             have q20 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (B.w k) 1 RankCircuits.Cash.Proof.eps))
                                                             have q21 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (B.w k)) q15 q20
                                                             have q22 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q21 (And.right (And.right q18))
                                                             have q25 := fun (q23 : 0 < q2⁻¹) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _
                                                               (@RankCircuits.Cash.Proof.normAtom ℝ q3 (q2⁻¹)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q14)
                                                               (@RankCircuits.Cash.Proof.azr ℝ _ _)) q23
                                                             have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q28 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) q27
                                                             have q29 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps))
                                                             have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q28 q29
                                                             have q32 := fun (q26 : q2 ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q30 q26
                                                             have q33 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q3 q2)
                                                             have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre L.r 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q36 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 L.r) q35
                                                             have q37 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                                               (RankCircuits.Cash.Proof.pre L.r 1 RankCircuits.Cash.Proof.eps))
                                                             have q38 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q36 q37
                                                             have q39 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q38 (And.left (And.right q18))
                                                             have q40 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre B.t 1 RankCircuits.Cash.Proof.eps))
                                                             have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 B.t) q15 q40
                                                             have q42 := And.left (And.right (And.right (And.right (facts g k))))
                                                             have q43 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q41 q42
                                                             have q44 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre B.t 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                                               ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre L.r 1 RankCircuits.Cash.Proof.eps))
                                                             have q45 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q43 q19 q44
                                                             have q46 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q39 q45 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                               (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q40) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                             have q47 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast L.V)
                                                             have q48 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre s.P 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q49 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 s.P) q48
                                                             have q50 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q47 q49 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                             have q51 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q50 (And.left (And.right (facts g k)))
                                                             have q52 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre s.P 1 RankCircuits.Cash.Proof.eps))
                                                             have q53 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 s.P) q15 q52
                                                             have q54 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q53 (And.left (facts g k))
                                                             have q55 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q51 q54 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                                               (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                                             have q56 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast L.V) 1 RankCircuits.Cash.Proof.eps)
                                                             have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
                                                             have q58 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre B.t 1 RankCircuits.Cash.Proof.eps)
                                                             have q59 := RankCircuits.Cash.Proof.preR (Nat.cast L.V) _ _ _ 1 q58
                                                             have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
                                                             have q61 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast L.V) 1 RankCircuits.Cash.Proof.eps))
                                                               (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast L.V) 1 (RankCircuits.Cash.Proof.pre B.t 1 RankCircuits.Cash.Proof.eps)))
                                                             have q62 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q57 q60 q61
                                                             have q63 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q46 q55 q62
                                                             have q64 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3)
                                                               (@RankCircuits.Cash.Proof.normAtom ℝ q3 B.t) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q47 q62
                                                             have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast L.V) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q66 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast L.V) 1 (RankCircuits.Cash.Proof.pre B.t 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 0⟩)
                                                               (⟨0, 1, 0⟩) rfl
                                                             have q67 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q65 q66 q14
                                                             have q68 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q64 q67)
                                                               (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                             have q69 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q68 (And.left (And.right (And.right (facts g k))))
                                                             have q70 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q63 q69 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                               (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ q65 (@RankCircuits.Cash.Proof.azr ℝ _ _)) q66 (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                                             have q71 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q73 := fun (q34 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                                               (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps))) => have q72 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q34 q70 q71 :);
                                                               (RankCircuits.Cash.Proof.hfalse q72 :)
                                                             have q74 := Or.resolve_right (Or.imp q25 q32 (And.left (And.right q33))) q73
                                                             have q75 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q22 q74 q6
                                                             have q76 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q19 q75 q9
                                                             have q78 := fun (q1 : ¬0 < L.r * (B.w k / q2)) => have q13 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q12
                                                               (@RankCircuits.Cash.Proof.negLT ℝ _ _ _ q1) :); have q77 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q13 q76
                                                               (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) :); (RankCircuits.Cash.Proof.hfalse q77 :)
                                                             exact Classical.byContradiction q78)
                                                          | (set_option backward.isDefEq.respectTransparency false in
                                                             rename_i qi1 _
                                                             have q3 := And.right (And.right (And.right (And.right (facts g k))))
                                                             have q7 := fun (q1 : ¬0 < L.r * B.w k) => have q2 : ((L.r * B.w k) : ℝ) ≤ 0 := ((not_lt.mp q1) :); have q4 : (0 : ℝ) < L.r := ((And.left q3) :);
                                                               have q5 : (0 : ℝ) < (B.w k) := ((And.right (And.right q3)) :); (lt_irrefl _ (by linear_combination q2 + (mul_pos (sub_pos.mpr q4) (sub_pos.mpr q5)) : (0 : ℝ) < 0) :)
                                                             exact Classical.byContradiction q7))

lemma wy_pos (k) : 0 < L.wy k := mul_pos g.block.t_pos (g.wx_pos _)

lemma x_pin (hp : p ∈ L.X a j) (k : s.axes) :
    |p k - B.C j k - knot (B.w k) (Ink.x (a k))| < B.w k/L.U/2 := by
  have h := hp k
  simp [dx,wx,← sub_sub] at h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := B.w k.val
   let q3 := |p k.val - B.C j k.val - knot q2 (Ink.x (a k))|
   let q4 : ℝ := Nat.cast L.U
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q6 := And.right (And.right (And.right (facts g k.val)))
   let q7 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q8 := @RankCircuits.Cash.Proof.certify _ q7 RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.right (And.right (And.right q6)))
   let q10 := q4⁻¹
   have q12 := fun (q9 : 0 < q10) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q10 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q10)
     (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q9
   let q14 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
   have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q4) q15
   have q17 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
   have q18 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) q16 q17
   have q20 := fun (q13 : q4 ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q18 q13
   have q21 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q7 q4)
   let q23 := RankCircuits.Cash.Proof.pre L.r 1 RankCircuits.Cash.Proof.eps
   have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q25 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 L.r) q24
   have q26 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q23)
   have q27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q7) q25 q26
   have q28 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q27 (And.left (And.right (And.right q6)))
   have q29 := @RankCircuits.Cash.Proof.azl ℝ q7 RankCircuits.Cash.Proof.z
   have q30 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) q29
   have q31 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q23)
   have q32 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 L.r) q30 q31
   have q33 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q32 (And.left (And.right q6))
   let q34 := RankCircuits.Cash.Proof.pre B.t 1 RankCircuits.Cash.Proof.eps
   have q35 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34)
   have q36 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 B.t) q30 q35
   have q37 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q36 (And.left q6)
   have q38 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q23) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34)
   have q39 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q33 q37 q38
   have q40 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q28 q39 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q23 _ _ rfl)
     (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q41 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Nat.cast L.V)
   have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre s.P 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q43 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 s.P) q42
   have q44 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q41 q43 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q45 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q44 (And.left (And.right (facts g k.val)))
   have q46 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre s.P 1 RankCircuits.Cash.Proof.eps))
   have q47 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 s.P) q30 q46
   have q48 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q47 (And.left (facts g k.val))
   have q49 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q45 q48 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ _))
   let q50 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast L.V) 1 RankCircuits.Cash.Proof.eps
   have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q7 q50) rfl
   have q52 := RankCircuits.Cash.Proof.preR (Nat.cast L.V) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q7 q34)
   have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 rfl
   have q54 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q50) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast L.V) 1 q34))
   have q55 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q51 q53 q54
   have q56 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q40 q49 q55
   have q57 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q7) (@RankCircuits.Cash.Proof.normAtom ℝ q7 B.t) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q41 q55
   have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q59 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre (Nat.cast L.V) 1 q34) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q58 q59 q29
   have q61 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q57 q60) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q62 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q61 (And.left (And.right (And.right (facts g k.val))))
   have q63 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q56 q62 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q58 (@RankCircuits.Cash.Proof.azl ℝ _ _)) q59
     (@RankCircuits.Cash.Proof.azr ℝ _ _))
   have q64 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q66 := fun (q22 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14)) => have q65 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q22 q63 q64 :);
     (RankCircuits.Cash.Proof.hfalse q65 :)
   have q67 := Or.resolve_right (Or.imp q12 q20 (And.left (And.right q21))) q66
   have q68 := @RankCircuits.Cash.Proof.epsL ℝ q7 (RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps)
   have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q68) rfl
   have q70 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q8 q67 q69
   have q71 := RankCircuits.Cash.Proof.preL q10 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q7 q23)
   have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q71) (@Eq.refl Bool true)
   let q73 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps)
   have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q73) (@Eq.refl Bool true)
   let q75 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q10 1 q23)
   have q76 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q73) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q75)
   have q77 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q74 q72 q76
   have q78 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q70 q28 q77
   have q79 := RankCircuits.Cash.Proof.preR q10 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q7 q23)
   have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q79) (@Eq.refl Bool true)
   have q81 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 L.r) (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.div_rule ℝ _ q2 q4) (@RankCircuits.Cash.Proof.normMul ℝ _ q2 q10 _ _ _
     (@RankCircuits.Cash.Proof.normAtom ℝ _ q2) (@RankCircuits.Cash.Proof.normAtom ℝ _ q10) q69)) q80
   have q82 := @RankCircuits.Cash.Proof.epsL ℝ q7 RankCircuits.Cash.Proof.eps
   have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q82 rfl
   have q84 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q7 2) q83
   have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q75) (@Eq.refl Bool true)
   have q86 := @RankCircuits.Cash.Proof.normMul ℝ _ (L.r * (q2 / q4)) ((2)⁻¹) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q75) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨1, 0, 1⟩ q75) q81 q84 q85
   have q87 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ _) q86
   let q88 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q90 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q89
   have q91 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q75) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q88)
   have q92 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q87 q90 q91
   have q93 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q92 h
   have q94 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl
   have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q75) rfl
   have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q88) (@Eq.refl Bool true)
   have q97 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q75) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q88)
   have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q95 q96 q97
   have q99 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q93 q94 q98
   have q100 := @RankCircuits.Cash.Rules.div_rule ℝ q7 (q2 / q4) 2
   have q101 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q7 2) q83
   have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q73) rfl
   have q103 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q7 q2 q4) (@RankCircuits.Cash.Proof.normMul ℝ _ q2 q10 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2) (@RankCircuits.Cash.Proof.normAtom ℝ _ q10) q69)
   have q104 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q103 q101 q102
   have q105 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q73 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q106 := @RankCircuits.Cash.Proof.normNeg ℝ _ (q2 / q4 / 2) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q73) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q73) (Eq.trans q100 q104) q105
   have q107 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q106 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q73) rfl
   have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q88) rfl
   have q111 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q73) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q88)
   have q112 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q109 q110 q111
   have q116 := fun (q1 : ¬q3 < q2 / q4 / 2) => have q108 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q107 (@RankCircuits.Cash.Proof.negLT ℝ _ q3 _ q1) :);
     have q113 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q108 q94 q112 :); have q114 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q99 q113
     (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q88 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q115 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q78 q114 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q75 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q73 _ _ (@Eq.refl Bool true)) q29) :); (RankCircuits.Cash.Proof.hfalse q115 :)
   exact Classical.byContradiction q116)

lemma wfit (k) :
    (1+B.t) * (L.r * (B.w k / L.U)) < B.w k / L.V ∧
    B.t * (L.r * (B.w k / L.U)) < B.w k / L.V := by
  have f := g.facts k
  have wp : 0 < B.w k := g.block.w_pos k
  have up : 0 < (L.U:ℝ) := by (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1
                               have q2 := And.right (And.right (And.right (And.right (And.right f))))
                               have q4 := And.left (And.right (And.right (And.right (And.right f))))
                               have q12 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast L.U))) => have q3 : (L.r : ℝ) < 1 := ((And.left q2) :); have q5 : (0 : ℝ) < L.r := (q4 :); have q6 : (0 : ℝ) < B.t := ((And.left (And.right (And.right
                                 (And.right f)))) :); have q7 : (0 : ℝ) < s.P := ((And.left f) :); have q8 : (s.P : ℝ) ≤ (Nat.cast L.V) := ((And.left (And.right f)) :);
                                 have q9 : (((1 + B.t) * Nat.cast L.V) : ℝ) ≤ (Nat.cast L.U) := ((And.left (And.right (And.right f))) :); have q10 : ((Nat.cast L.U) : ℝ) ≤ 0 := ((not_lt.mp q1) :);
                                 (lt_irrefl _ (by linear_combination (mul_pos (add_pos (add_pos (sub_pos.mpr q3) (sub_pos.mpr q5)) (sub_pos.mpr q6)) (add_pos_of_pos_of_nonneg (sub_pos.mpr q7)
                                                    (sub_nonneg.mpr q8))) + q9 + q10 : (0 : ℝ) < 0) :)
                               exact Classical.byContradiction q12)
  have vp : 0 < (L.V:ℝ) := by (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1
                               have q6 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast L.V))) => have q2 : ((Nat.cast L.V) : ℝ) ≤ 0 := ((not_lt.mp q1) :); have q3 : (s.P : ℝ) ≤ (Nat.cast L.V) := ((And.left (And.right f)) :);
                                 have q4 : (0 : ℝ) < s.P := ((And.left f) :); (lt_irrefl _ (by linear_combination q2 + q3 + q4 : (0 : ℝ) < 0) :)
                               exact Classical.byContradiction q6)
  constructor <;> field_simp <;> (first
                                  | (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1
                                     have q2 := And.right (And.right (And.right (And.right (And.right f))))
                                     have q5 := And.left (And.right (And.right (And.right (And.right f))))
                                     have q11 := fun (q1 : ¬(1 + B.t) * L.r * Nat.cast L.V < Nat.cast L.U) => have q3 : (L.r : ℝ) < 1 := ((And.left q2) :); have q4 : (L.r : ℝ) < 1 := ((And.left q2) :); have q6 : (0 : ℝ) < L.r := (q5 :);
                                       have q7 : (0 : ℝ) < B.t := ((And.left (And.right (And.right (And.right f)))) :); have q8 : ((Nat.cast L.U) : ℝ) ≤ ((1 + B.t) * L.r * Nat.cast L.V) := ((not_lt.mp q1) :);
                                       have q9 : (((1 + B.t) * Nat.cast L.V) : ℝ) ≤ (Nat.cast L.U) := ((And.left (And.right (And.right f))) :);
                                       (lt_irrefl _ (by linear_combination (mul_pos (sub_pos.mpr q3) (mul_pos (add_pos (add_pos (sub_pos.mpr q4) (sub_pos.mpr q6)) (sub_pos.mpr q7)) (sub_pos.mpr vp))) + q8 + q9 : (0 : ℝ) < 0) :)
                                     exact Classical.byContradiction q11)
                                  | (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1
                                     have q4 := And.right (And.right (And.right (And.right (And.right f))))
                                     have q7 := And.left (And.right (And.right (And.right (And.right f))))
                                     have q12 := fun (q1 : ¬B.t * L.r * Nat.cast L.V < Nat.cast L.U) => have q2 : (((1 + B.t) * Nat.cast L.V) : ℝ) ≤ (Nat.cast L.U) := ((And.left (And.right (And.right f))) :);
                                       have q3 : ((Nat.cast L.U) : ℝ) ≤ (B.t * L.r * Nat.cast L.V) := ((not_lt.mp q1) :); have q5 : (L.r : ℝ) < 1 := ((And.left q4) :); have q6 : (L.r : ℝ) < 1 := ((And.left q4) :);
                                       have q8 : (0 : ℝ) < L.r := (q7 :); have q9 : (0 : ℝ) < B.t := ((And.left (And.right (And.right (And.right f)))) :); have q10 : (0 : ℝ) < L.r := (q7 :);
                                       (lt_irrefl _ (by linear_combination q2 + q3 + (mul_pos (sub_pos.mpr q5) (mul_pos (add_pos (add_pos (sub_pos.mpr q6) (sub_pos.mpr q8)) (sub_pos.mpr q9)) (sub_pos.mpr vp))) + (mul_pos (sub_pos.mpr q10)
                                                          (sub_pos.mpr vp)) : (0 : ℝ) < 0) :)
                                     exact Classical.byContradiction q12))

lemma z_pin (hp : p ∈ L.Z a j) (k : s.axes) :
    |p k - (B.C j k + B.D k) - knot (B.w k) (Ink.z (a k))| < B.w k/L.V/2 := by
  have h := hp k
  simp [dz,wz,wx] at h
  rw [sub_sub]
  refine h.trans_lt ?_
  exact (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)).mpr (g.wfit k).1

lemma x_dom (hp : p ∈ L.X a j) : p ∈ B.bx j := by
  intro k
  by_cases hk : k ∈ s.axes
  · have vp := g.x_pin hp ⟨k,hk⟩
    have w := abs_knot_add (g.block.w_pos k) (Ink.x (a ⟨k,hk⟩))
    dsimp only at vp
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := p k - B.C j k
     let q3 := |q2|
     let q4 := B.w k
     let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q7 := RankCircuits.Cash.Proof.pre (B.C j k) 1 RankCircuits.Cash.Proof.eps
     have q8 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q9 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 (B.C j k)) q8
     let q10 := RankCircuits.Cash.Proof.pre (p k) 1 RankCircuits.Cash.Proof.eps
     let q11 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10
     let q12 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7
     have q13 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 (p k)) q9 (@RankCircuits.Cash.Proof.ajs ℝ q6 q11 q12)
     let q14 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
     have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q16 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q15
     let q17 := RankCircuits.Cash.Proof.node q12 q11
     let q18 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14
     have q19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q13 q16 (@RankCircuits.Cash.Proof.ajs ℝ q6 q17 q18)
     have q21 := fun (q5 : |q2| = q2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q19 q5
     have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q25 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
     have q26 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q23 q24 q25
     let q27 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
     have q28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q13 q26) q16 (@RankCircuits.Cash.Proof.ajs ℝ q6 q27 q18)
     have q30 := fun (q22 : |q2| = -q2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q28 q22
     have q31 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q6 q2)
     let q33 := knot q4 (Ink.x (a ⟨k, hk⟩))
     have q34 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q6 q33)
     let q35 := RankCircuits.Cash.Proof.pre q33 1 RankCircuits.Cash.Proof.eps
     have q36 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q37 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q33) q36
     let q38 := RankCircuits.Cash.Proof.pre |q33| 1 RankCircuits.Cash.Proof.eps
     let q39 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q35
     have q40 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q38) q39
     have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 (|q33|)) q37 q40
     have q42 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q41 (And.left q34)
     have q43 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q44 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
     have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q44 rfl
     have q46 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 2) q45
     have q47 := @RankCircuits.Cash.Proof.epsR ℝ q6 (RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps)
     have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q47 rfl
     have q49 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q46 q48
     have q50 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 q4 2) q49
     have q51 := @RankCircuits.Cash.Rules.div_rule ℝ q6 (q4 / Nat.cast L.U) 2
     have q52 := @RankCircuits.Cash.Rules.div_rule ℝ q6 q4 (Nat.cast L.U)
     have q53 := @RankCircuits.Cash.Proof.normAtom ℝ q6 ((Nat.cast L.U)⁻¹)
     have q54 := @RankCircuits.Cash.Proof.epsL ℝ q6 (RankCircuits.Cash.Proof.pre (Nat.cast L.U)⁻¹ 1 RankCircuits.Cash.Proof.eps)
     have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q4 _ _ _ 1 q54) rfl
     have q56 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q53 q55
     let q57 := RankCircuits.Cash.Proof.pre q4 1 (RankCircuits.Cash.Proof.pre (Nat.cast L.U)⁻¹ 1 RankCircuits.Cash.Proof.eps)
     have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q57) (@Eq.refl Bool true)
     have q59 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q52 q56) q46 q58
     have q60 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 (|q33|)) (Eq.trans q51 q59) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q61 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q62 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q57 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     let q63 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q38
     have q64 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q38) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q57) q63 (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 1⟩ q57) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q61 q62 q25
     have q65 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q50 (RankCircuits.Cash.Proof.normNeg _ _ _ q60 q64) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q66 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q65 w
     have q67 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 2) q45
     have q68 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q67 q48
     have q69 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 q4 2) q68
     have q70 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q71 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q69 q70) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q73 := q2 - q33
     let q74 := |q73|
     let q75 := RankCircuits.Cash.Proof.pre q74 1 RankCircuits.Cash.Proof.eps
     have q76 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q77 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q74) q76
     let q78 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q75
     have q79 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q57) q78
     have q80 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q51 q59) q77 q79
     have q81 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q80 vp
     have q83 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q57 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     let q84 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14
     have q85 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q83 (@RankCircuits.Cash.Proof.azr ℝ q6 q84)
     have q86 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q85 (@RankCircuits.Cash.Proof.aj ℝ q6 q78 q84)
     have q87 := @RankCircuits.Cash.Proof.aj ℝ q6 q63 (RankCircuits.Cash.Proof.node q78 q84)
     have q88 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q86 q87) q70 (@RankCircuits.Cash.Proof.azr ℝ _ _)
     have q90 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q13 q37 (@RankCircuits.Cash.Proof.left0 ℝ _ q12 q11 q39 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q12 q39) (@RankCircuits.Cash.Proof.aj ℝ _ _ q11))
     have q91 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q92 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q35
     have q93 := @RankCircuits.Cash.Proof.both ℝ _ q12 q39 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q92 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q23 q91 q25
     have q94 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q93 q24 q25
     have q95 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q74) (RankCircuits.Cash.Proof.normNeg _ _ _ q90 q94) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q96 := @And.right (0 ≤ |q73|) (q73 ≤ |q73| ∧ -q73 ≤ |q73| ∧ (|q73| = q73 ∨ |q73| = -q73)) (@RankCircuits.Cash.Rules.abs_rule ℝ q6 q73)
     have q97 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q95 (And.left q96)
     let q98 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q75
     have q99 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q92 q12 RankCircuits.Cash.Proof.z q92 q23 (@RankCircuits.Cash.Proof.azl ℝ q6 q92)
     have q100 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q99 q24 (@RankCircuits.Cash.Proof.azr ℝ q6 q92)
     let q101 := RankCircuits.Cash.Proof.node q98 q18
     have q102 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q18 q98) q100 (@RankCircuits.Cash.Proof.aj ℝ q6 q101 q92)
     have q104 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q105 := @RankCircuits.Cash.Proof.both ℝ _ q78 q84 q98 q18 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q104 q15 q25
     have q106 := @RankCircuits.Cash.Proof.left1 ℝ _ q63 (RankCircuits.Cash.Proof.node q78 q84) q101 RankCircuits.Cash.Proof.z q63 q105 (@RankCircuits.Cash.Proof.azr ℝ q6 q63)
     have q107 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q106 (@RankCircuits.Cash.Proof.aj ℝ q6 q63 q92)
     have q112 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ q92 _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 (|q33|))
       (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q39 q92 q37 q91) (@RankCircuits.Cash.Proof.aj ℝ _ _ q92)) (And.left (And.right q34))
     have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q114 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q92 q12 q39 _ _ _ q8 q36 q25) q113 q25
     have q115 := RankCircuits.Cash.Proof.normNeg _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q90 q94) q114
     have q116 := @RankCircuits.Cash.Proof.aj ℝ q6 q98 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q12 q39) q11)
     have q117 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q74) q115 q116
     have q118 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q117 (And.left (And.right q96))
     have q119 := @RankCircuits.Cash.Proof.right0 ℝ _ q12 q39 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) RankCircuits.Cash.Proof.z q39 q8 (@RankCircuits.Cash.Proof.azl ℝ q6 q39)
     have q120 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q119 q113 (@RankCircuits.Cash.Proof.azr ℝ q6 q39)
     have q121 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q18 q98) q120 (@RankCircuits.Cash.Proof.aj ℝ q6 q101 q39)
     have q127 := fun (q1 : ¬q3 ≤ q4 / 2) => have q72 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q71 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q82 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q72 q81
       (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q78 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q78 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
       have q89 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q66 q82 q88 :); have q110 := (fun (q32 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q18 q17)) =>
       have q103 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q32 q97 q102 :); have q108 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q89 q103 q107 :);
       have q109 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q42 q108 (@RankCircuits.Cash.Proof.both ℝ _ _ q39 q63 q92 _ _ _ q61 q91 q25) :); (RankCircuits.Cash.Proof.hfalse q109 :) :); have q125 := (fun
       (q111 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q18 q27)) => have q122 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q111 q118 q121 :);
       have q123 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q89 q122 (@RankCircuits.Cash.Proof.right0 ℝ _ q101 q39 _ q63 _ q106 (@RankCircuits.Cash.Proof.aj ℝ _ q63 q39)) :);
       have q124 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q112 q123 (@RankCircuits.Cash.Proof.both ℝ _ _ q92 q63 q39 _ _ _ q61 q36 q25) :); (RankCircuits.Cash.Proof.hfalse q124 :) :);
       (Or.elim (Or.imp q21 q30 (And.right (And.right q31))) q110 q125 :)
     exact Classical.byContradiction q127)
  · have h := hp k
    simp [dx,wx,hk] at h
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q2 := And.right (And.right (And.right (And.right (facts g k))))
     have q7 := fun (q1 : ¬|p k - B.C j k| ≤ B.w k / 2) => have q3 : (0 : ℝ) < (B.w k) := ((And.right (And.right q2)) :); have q4 : (L.r : ℝ) < 1 := ((And.left (And.right q2)) :);
       have q5 : ((B.w k / 2) : ℝ) < (|p k - B.C j k|) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination (mul_pos (sub_pos.mpr q3) (sub_pos.mpr q4)) + 2 * h + 2 * q5 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q7)

lemma z_interior (hp : p ∈ L.Z a j) : p ∈ interior (B.bz s j) := by
  refine rect_interior.mpr fun k => ?_
  by_cases hk : k ∈ s.axes
  · have vp := g.z_pin hp ⟨k,hk⟩
    have w := abs_knot_add (g.block.w_pos k) (Ink.z (a ⟨k,hk⟩))
    dsimp only at vp
    simp [Block.wz,hk]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := p k - (B.C j k + B.D k)
     let q3 := |q2|
     let q4 := B.w k
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q7 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q8 := |q2|
     have q9 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (B.C j k)) (@RankCircuits.Cash.Proof.normAtom ℝ q7 (B.D k)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q10 := RankCircuits.Cash.Proof.pre (B.C j k) 1 RankCircuits.Cash.Proof.eps
     have q11 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q12 := RankCircuits.Cash.Proof.pre (B.D k) 1 RankCircuits.Cash.Proof.eps
     have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q14 := @RankCircuits.Cash.Proof.azl ℝ q7 RankCircuits.Cash.Proof.z
     have q15 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q11 q13 q14
     let q16 := RankCircuits.Cash.Proof.pre (p k) 1 RankCircuits.Cash.Proof.eps
     let q17 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q16
     let q18 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
     have q19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (p k)) (RankCircuits.Cash.Proof.normNeg _ _ _ q9 q15) (@RankCircuits.Cash.Proof.ajs ℝ q7 q17 q18)
     let q20 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
     have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q22 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q21
     let q23 := RankCircuits.Cash.Proof.node q18 q17
     let q24 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q20
     have q25 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q19 q22 (@RankCircuits.Cash.Proof.ajs ℝ q7 q23 q24)
     have q27 := fun (q6 : q8 = q2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q25 q6
     have q29 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q30 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q32 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q30 q31 q14
     have q33 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q32 q29 q14
     have q34 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q19 q33) q22 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q24)
     have q36 := fun (q28 : q8 = -q2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q34 q28
     have q37 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q7 q2)
     let q39 := knot q4 (Ink.z (a ⟨k, hk⟩))
     have q40 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q7 q39)
     let q41 := RankCircuits.Cash.Proof.pre q39 1 RankCircuits.Cash.Proof.eps
     have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q43 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q39) q42
     let q44 := RankCircuits.Cash.Proof.pre |q39| 1 RankCircuits.Cash.Proof.eps
     let q45 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q41
     have q46 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q44) q45
     have q47 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (|q39|)) q43 q46
     have q48 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q47 (And.left q40)
     let q49 := q2 - q39
     let q50 := |q49|
     have q51 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q19 q43 (@RankCircuits.Cash.Proof.ajs ℝ q7 q23 q45)
     have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q53 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q41
     let q54 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
     let q55 := RankCircuits.Cash.Proof.node q54 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
     have q56 := @RankCircuits.Cash.Proof.both ℝ _ q45 q23 q53 q55 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q52 q33 q14
     let q57 := RankCircuits.Cash.Proof.pre q50 1 RankCircuits.Cash.Proof.eps
     let q58 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q57
     have q59 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q53 q58) q55
     have q60 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q58 q53) q59
     have q61 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q50) (RankCircuits.Cash.Proof.normNeg _ _ _ q51 q56) q60
     have q62 := @And.right (0 ≤ |q49|) (q49 ≤ |q49| ∧ -q49 ≤ |q49| ∧ (|q49| = q49 ∨ |q49| = -q49)) (@RankCircuits.Cash.Rules.abs_rule ℝ q7 q49)
     have q63 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q61 (And.left q62)
     have q64 := @RankCircuits.Cash.Proof.epsL ℝ q7 RankCircuits.Cash.Proof.eps
     have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q64 rfl
     have q66 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q7 2) q65
     let q67 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
     have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q67) rfl
     have q69 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q4) q66 q68
     have q70 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q7 q4 2) q69
     have q71 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q67 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q72 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q70 q71) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q75 := @RankCircuits.Cash.Rules.div_rule ℝ q7 (q4 / Nat.cast L.V) 2
     have q76 := @RankCircuits.Cash.Rules.div_rule ℝ q7 q4 (Nat.cast L.V)
     have q77 := @RankCircuits.Cash.Proof.normAtom ℝ q7 ((Nat.cast L.V)⁻¹)
     have q78 := @RankCircuits.Cash.Proof.epsL ℝ q7 (RankCircuits.Cash.Proof.pre (Nat.cast L.V)⁻¹ 1 RankCircuits.Cash.Proof.eps)
     have q79 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q4 _ _ _ 1 q78) rfl
     have q80 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q4) q77 q79
     let q81 := RankCircuits.Cash.Proof.pre q4 1 (RankCircuits.Cash.Proof.pre (Nat.cast L.V)⁻¹ 1 RankCircuits.Cash.Proof.eps)
     have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q81) (@Eq.refl Bool true)
     have q83 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans q76 q80) q66 q82
     have q84 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q85 := @RankCircuits.Cash.Proof.normNeg ℝ _ q50 q58 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q57) (@RankCircuits.Cash.Proof.normAtom ℝ q7 q50) q84
     let q86 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q81
     have q87 := @RankCircuits.Cash.Proof.ajs ℝ q7 q86 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q57)
     have q88 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q75 q83) q85 q87
     have q89 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q88 vp
     have q90 := @RankCircuits.Cash.Proof.left1 ℝ _ q53 q58 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q57) RankCircuits.Cash.Proof.z q53 q84 (@RankCircuits.Cash.Proof.azr ℝ q7 q53)
     let q91 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q20
     let q92 := RankCircuits.Cash.Proof.node q91 q86
     have q93 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q90 (@RankCircuits.Cash.Proof.aj ℝ q7 q91 q86) (@RankCircuits.Cash.Proof.aj ℝ q7 q53 q92)
     have q94 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q53 q92) (RankCircuits.Cash.Proof.node q54 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q16) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 1⟩ q67)))
     have q96 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (|q39|)) (Eq.trans q75 q83) (@RankCircuits.Cash.Proof.aj ℝ _ _ q86)
     have q97 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q98 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q81 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     let q99 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q44
     have q100 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q44) q86 q99 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q81) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q97 q98 q14
     have q101 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q67) (RankCircuits.Cash.Proof.node q99 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q81))
     have q102 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q70 (RankCircuits.Cash.Proof.normNeg _ _ _ q96 q100) q101
     have q103 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q102 w
     have q105 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q91 q86 q24 _ _ _ _ q21 q98 q14) (@RankCircuits.Cash.Proof.azr ℝ q7 q53)
     have q106 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q105 (@RankCircuits.Cash.Proof.aj ℝ q7 q99 q53)
     have q107 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q108 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q67 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q109 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q107 q108 q14
     have q110 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q15 q109 q14
     have q111 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.node q99 q53)
     have q112 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q106 q110 q111
     have q117 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ q53 _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (|q39|))
       (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q45 q53 q43 q52) (@RankCircuits.Cash.Proof.aj ℝ _ _ q53)) (And.left (And.right q40))
     have q118 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q50) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q51 q56)
       (@RankCircuits.Cash.Proof.both ℝ _ q53 q55 q45 q23 _ _ _ q42 (@RankCircuits.Cash.Proof.both ℝ _ q54 _ q18 q17 _ _ _ q15 q107 q14) q14)) (@RankCircuits.Cash.Proof.right0 ℝ _ q45 q23 q58 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q58 q45)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ q23))
     have q119 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q118 (And.left (And.right q62))
     have q121 := @RankCircuits.Cash.Proof.left1 ℝ _ q45 q58 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q57) RankCircuits.Cash.Proof.z q45 q84 (@RankCircuits.Cash.Proof.azr ℝ q7 q45)
     have q122 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q121 (@RankCircuits.Cash.Proof.aj ℝ q7 q91 q86) (@RankCircuits.Cash.Proof.aj ℝ q7 q45 q92)
     have q123 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node q45 q92) (RankCircuits.Cash.Proof.node q18 (RankCircuits.Cash.Proof.node q17 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q67)))
     have q124 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q122 q123
     have q127 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q91 q86 q24 _ _ _ _ q21 q98 q14) (@RankCircuits.Cash.Proof.azr ℝ q7 q45)
     have q128 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q127 (@RankCircuits.Cash.Proof.aj ℝ q7 q99 q45)
     have q129 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q29 q108 q14
     have q130 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q32 q129 q14
     have q131 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.node q99 q45)
     have q132 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q128 q130 q131
     have q137 := fun (q1 : ¬q3 < q4 / 2) => have q73 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q72 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :); have q74 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q63 q73
       (@RankCircuits.Cash.Proof.both ℝ _ _ q55 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.left1 ℝ _ q54 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q54 _))
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q95 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q74 q89 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q93 q94) :); have q115 := (fun
       (q38 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q24 q23)) => have q104 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q38 q103 (@RankCircuits.Cash.Proof.both ℝ _ q24 q23 _ _ _ _ _
       (@RankCircuits.Cash.Proof.right1 ℝ _ q99 _ q24 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q24 _) (@RankCircuits.Cash.Proof.aj ℝ _ q99 _)) (@RankCircuits.Cash.Proof.left1 ℝ _ q18 q17 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q17 _)
       (@RankCircuits.Cash.Proof.aj ℝ _ q18 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q113 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q95 q104 q112 :);
       have q114 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q48 q113 (@RankCircuits.Cash.Proof.both ℝ _ _ q45 q99 q53 _ _ _ q97 q52 q14) :); (RankCircuits.Cash.Proof.hfalse q114 :) :);
       have q120 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q119 q73 (@RankCircuits.Cash.Proof.both ℝ _ _ q23 q91 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q91) (@RankCircuits.Cash.Proof.left1 ℝ _ q18 q17 _ _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ q17 _) (@RankCircuits.Cash.Proof.aj ℝ _ q18 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q125 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q120 q89 q124 :);
       have q135 := (fun (q116 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q24 q55)) => have q126 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q116 q103
       (@RankCircuits.Cash.Proof.both ℝ _ q24 q55 _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q99 _ q24 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q24 _) (@RankCircuits.Cash.Proof.aj ℝ _ q99 _)) (@RankCircuits.Cash.Proof.left1 ℝ _ q54 _ _ _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q54 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
       have q133 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q125 q126 q132 :); have q134 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q117 q133
       (@RankCircuits.Cash.Proof.both ℝ _ _ q53 q99 q45 _ _ _ q97 q42 q14) :); (RankCircuits.Cash.Proof.hfalse q134 :) :); (Or.elim (Or.imp q27 q36 (And.right (And.right q37))) q115 q135 :)
     exact Classical.byContradiction q137)
  · have h := hp k
    simp [dz,wz,wx,Block.wz,hk] at h ⊢
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q3 := And.right (And.right (And.right (And.right (facts g k))))
     have q6 := And.left (And.right (And.right (And.right (facts g k))))
     have q12 := fun (q1 : ¬|p k - (B.C j k + B.D k)| < (1 + B.t) * B.w k / 2) => have q4 : (L.r : ℝ) < 1 := ((And.left (And.right q3)) :); have q5 : (0 : ℝ) < L.r := ((And.left q3) :); have q7 : (0 : ℝ) < B.t := (q6 :);
       have q8 : (0 : ℝ) < (B.w k) := ((And.right (And.right q3)) :); have q9 : (L.r : ℝ) < 1 := ((And.left (And.right q3)) :); have q10 : (((1 + B.t) * B.w k / 2) : ℝ) ≤ (|p k - (B.C j k + B.D k)|) := ((not_lt.mp q1) :);
       (lt_irrefl _ (by linear_combination (mul_pos (mul_pos (add_pos (sub_pos.mpr q4) (add_pos (sub_pos.mpr q5) (sub_pos.mpr q7))) (sub_pos.mpr q8)) (sub_pos.mpr q9)) + 2 * h + 2 * q10 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q12)

lemma z_dom (hp : p ∈ L.Z a j) : p ∈ B.bz s j :=
  interior_subset (g.z_interior hp)

lemma y_dom (hp : p ∈ L.Y a) : p ∈ B.by' s := by
  intro k
  have h := hp k
  have f := g.facts k
  by_cases hk : k ∈ s.axes
  · have d := Ink.close (a ⟨k,hk⟩) (g.block.w_pos k)
    simp [dz,dx,wy,wx,Block.wy,hk] at h ⊢
    have := g.wfit k
    have vp : B.w k/L.V ≤ B.w k/s.P := by (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1
                                           let q2 := B.w k
                                           let q3 : ℝ := Nat.cast L.V
                                           let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                           let q6 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                           have q7 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q8 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q7
                                           have q9 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                           have q10 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q8 q9
                                           have q12 := fun (q4 : q3 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q10 q4
                                           let q14 := RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps
                                           have q15 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q14)
                                           have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                                           have q17 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q3⁻¹)) q16
                                           let q18 := RankCircuits.Cash.Proof.pre q3 1 q14
                                           have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q20 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q17 q19) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                           have q22 := fun (q13 : q3 * q3⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q20 q13
                                           have q23 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q3)
                                           have q24 := Or.imp q12 q22 (And.right (And.right (And.right q23)))
                                           have q26 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                                           have q27 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q26
                                           let q28 := RankCircuits.Cash.Proof.pre s.P 1 RankCircuits.Cash.Proof.eps
                                           have q29 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q28)
                                           have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.P) q27 q29
                                           have q31 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q30 (And.left f)
                                           have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q33 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.P) q32
                                           have q34 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q33 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                           have q35 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q34 (And.left (And.right f))
                                           have q36 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q31 q35 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ q32 (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                           have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q39 := fun (q25 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6)) =>
                                             have q38 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q25 q36 q37 :); (RankCircuits.Cash.Proof.hfalse q38 :)
                                           let q40 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                           have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q40) rfl
                                           have q42 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q18 RankCircuits.Cash.Proof.eps q18 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q18)
                                           have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q42 (@Eq.refl Bool true)
                                           let q44 := RankCircuits.Cash.Proof.pre q2 1 q18
                                           have q45 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q40) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q44)
                                           have q46 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q41 q43 q45
                                           have q47 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q24 q39) q46
                                           have q49 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q28)
                                           have q50 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q33 q49
                                           have q52 := fun (q48 : s.P = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q50 q48
                                           let q54 := RankCircuits.Cash.Proof.pre s.P⁻¹ 1 RankCircuits.Cash.Proof.eps
                                           have q55 := RankCircuits.Cash.Proof.preL s.P _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q54)
                                           have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q55 rfl
                                           have q57 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.P) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (s.P⁻¹)) q56
                                           let q58 := RankCircuits.Cash.Proof.pre s.P 1 q54
                                           have q59 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q60 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q57 q59) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                           have q62 := fun (q53 : s.P * s.P⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q60 q53
                                           have q63 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q5 s.P)
                                           have q64 := Or.imp q52 q62 (And.right (And.right (And.right q63)))
                                           have q66 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q68 := fun (q65 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q28)) =>
                                             have q67 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q65 q31 q66 :); (RankCircuits.Cash.Proof.hfalse q67 :)
                                           have q69 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q58 RankCircuits.Cash.Proof.eps q58 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q58)
                                           have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q69 (@Eq.refl Bool true)
                                           let q71 := RankCircuits.Cash.Proof.pre q2 1 q58
                                           let q72 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q71
                                           have q73 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q40) q72
                                           have q74 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q41 q70 q73
                                           have q75 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q64 q68) q74
                                           have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q71) (@Eq.refl Bool true)
                                           have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q40) rfl
                                           have q78 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q71) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
                                           have q79 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q76 q77 q78
                                           have q80 := @RankCircuits.Cash.Rules.div_rule ℝ q5 q2 (Nat.cast L.U)
                                           have q81 := @RankCircuits.Cash.Proof.normAtom ℝ q5 ((Nat.cast L.U)⁻¹)
                                           have q82 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (Nat.cast L.U)⁻¹ 1 RankCircuits.Cash.Proof.eps)
                                           have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q82) rfl
                                           have q84 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q81 q83
                                           have q85 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (RankCircuits.Cash.Proof.preL L.r _ _ _ 1 q82)
                                           have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 (@Eq.refl Bool true)
                                           have q87 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 L.r) (Eq.trans q80 q84) q86
                                           let q88 := RankCircuits.Cash.Proof.pre L.r 1 (RankCircuits.Cash.Proof.pre (Nat.cast L.U)⁻¹ 1 RankCircuits.Cash.Proof.eps)
                                           have q89 := RankCircuits.Cash.Proof.preL B.t _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q88)
                                           have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q89) (@Eq.refl Bool true)
                                           have q91 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 B.t) q87 q90
                                           have q92 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                                           have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q92 rfl
                                           have q94 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) q93
                                           let q95 := RankCircuits.Cash.Proof.pre B.t 1 q88
                                           let q96 := RankCircuits.Cash.Proof.pre q2 1 q95
                                           have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q96) (@Eq.refl Bool true)
                                           have q98 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q91 q94 q97
                                           have q99 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ _) q98
                                           have q100 := of_eq_true (eq_true hk)
                                           let q101 := p k - (B.D k + knot q2 (Ink.z (a ⟨k, q100⟩)) - knot q2 (Ink.x (a ⟨k, q100⟩)))
                                           let q102 := |q101|
                                           let q103 := RankCircuits.Cash.Proof.pre q102 1 RankCircuits.Cash.Proof.eps
                                           have q104 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q105 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q102) q104
                                           have q106 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q96) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q103)
                                           have q107 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q99 q105 q106
                                           have q108 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q107 h
                                           have q109 := @RankCircuits.Cash.Proof.preL ℝ _ s.P RankCircuits.Cash.Proof.eps q95 q95 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q95)
                                           have q110 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q28 q95 (RankCircuits.Cash.Proof.pre s.P 1 q95) 1 q109
                                           have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q110 (@Eq.refl Bool true)
                                           have q112 := @RankCircuits.Cash.Proof.preL ℝ _ s.P RankCircuits.Cash.Proof.eps q103 q103 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q103)
                                           have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q112 (@Eq.refl Bool true)
                                           let q114 := RankCircuits.Cash.Proof.pre s.P 1 q103
                                           let q115 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre s.P 1 q95)
                                           have q116 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q114) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q115)
                                           have q117 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q113 q111 q116
                                           have q118 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q103)
                                           have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q118 rfl
                                           have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q2 q6 q95 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q3 _ q95 q95 1
                                             (@RankCircuits.Cash.Proof.epsL ℝ q5 q95))) rfl
                                           let q121 := RankCircuits.Cash.Proof.pre q3 1 q103
                                           let q122 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q3 1 q95)
                                           have q123 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q121) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q122)
                                           have q124 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q119 q120 q123
                                           have q125 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q117 q124 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                             (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                           have q126 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q35 q108 q125
                                           have q127 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl
                                           have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q122) (@Eq.refl Bool true)
                                           have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q114) (@Eq.refl Bool true)
                                           let q130 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q122
                                           let q131 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q114
                                           have q132 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q128 q129 (@RankCircuits.Cash.Proof.aj ℝ q5 q130 q131)
                                           have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q121) (@Eq.refl Bool true)
                                           have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q115) (@Eq.refl Bool true)
                                           let q135 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q121
                                           let q136 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q115
                                           have q137 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q133 q134 (@RankCircuits.Cash.Proof.aj ℝ q5 q135 q136)
                                           have q138 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q130 q131) (RankCircuits.Cash.Proof.node q135 q136)
                                           have q139 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q132 q137 q138
                                           have q140 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q126 q127 q139
                                           have q141 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q14)
                                           have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q141 rfl
                                           have q143 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q3⁻¹)) q142
                                           have q144 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 q2 q3) q143
                                           have q145 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q54)
                                           have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q145 rfl
                                           have q147 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (s.P⁻¹)) q146
                                           have q148 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 q2 s.P) q147
                                           have q149 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre q2 1 q54) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q150 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q144 (RankCircuits.Cash.Proof.normNeg _ _ _ q148 q149) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                           have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q2 q28 q14 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ _ _ q14 q14 1
                                             (@RankCircuits.Cash.Proof.epsL ℝ q5 q14))) rfl
                                           have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q55) rfl
                                           let q154 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre s.P 1 q14)
                                           have q155 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q154) q72
                                           have q156 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q152 q153 q155
                                           have q159 := @And.left (0 ≤ |q101|) (q101 ≤ |q101| ∧ -q101 ≤ |q101| ∧ (|q101| = q101 ∨ |q101| = -q101)) (@RankCircuits.Cash.Rules.abs_rule ℝ q5 q101)
                                           have q160 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q102 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q102)
                                             (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q26) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q159
                                           have q161 := @RankCircuits.Cash.Proof.preR ℝ _ s.P q103 RankCircuits.Cash.Proof.eps q103 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q103)
                                           have q162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q161 (@Eq.refl Bool true)
                                           have q163 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q103)
                                           have q164 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q163 rfl
                                           have q165 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q114) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q121)
                                           have q166 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q162 q164 q165
                                           have q167 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q160 q35 q166
                                           have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q114) rfl
                                           have q169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q121) rfl
                                           have q170 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q114) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q121)
                                           have q171 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q168 q169 q170
                                           have q172 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q167 q127 q171
                                           have q173 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q96 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q174 := @RankCircuits.Cash.Proof.normNeg ℝ _ (B.t * (L.r * (q2 / Nat.cast L.U))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q96) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q96) q91 q173
                                           have q175 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 1 q14)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q96)
                                           have q176 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q144 q174 q175
                                           have q177 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q176 (And.right this)
                                           have q178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q110 rfl
                                           have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q2 q28 q14 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ _ _ q14 q14 1
                                             (@RankCircuits.Cash.Proof.epsL ℝ q5 q14))) rfl
                                           have q180 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q154) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q115)
                                           have q181 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q179 q178 q180
                                           have q182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q2 q6 q95 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q3 _ q95 q95 1
                                             (@RankCircuits.Cash.Proof.epsL ℝ q5 q95))) rfl
                                           have q183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q15) rfl
                                           let q184 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q44
                                           have q185 := @RankCircuits.Cash.Proof.ajs ℝ q5 q184 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q122)
                                           have q186 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q183 q182 q185
                                           have q187 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q181 q186 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q184 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q184)
                                             (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                           have q188 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q35 q177 q187
                                           have q189 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q172 q188 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                             (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.right0 ℝ _ q184 _ _ _ _
                                             (@RankCircuits.Cash.Proof.aj ℝ _ _ q184) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                           have q190 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q115 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q191 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q121 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q192 := @RankCircuits.Cash.Proof.left0 ℝ _ q135 q72 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q121) RankCircuits.Cash.Proof.z q72 q191 (@RankCircuits.Cash.Proof.azl ℝ q5 q72)
                                           have q193 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q192 (@RankCircuits.Cash.Proof.aj ℝ q5 q72 q184)
                                           let q194 := RankCircuits.Cash.Proof.node q72 q184
                                           have q195 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q193 q190 (@RankCircuits.Cash.Proof.azr ℝ q5 q194)
                                           have q196 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q154 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q197 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q122 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q198 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q114 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                           have q199 := @RankCircuits.Cash.Proof.both ℝ _ q130 q131 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q122) (RankCircuits.Cash.Proof.leaf
                                             ⟨0, 2, 0⟩ q114) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q197 q198 q26
                                           have q200 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q199 q196 q26
                                           have q201 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q200 q195 (@RankCircuits.Cash.Proof.azl ℝ q5 q194)
                                           have q205 := fun (q1 : ¬q2 / q3 ≤ q2 / s.P) => have q151 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q150 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                             have q157 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q31 q151 q156 :); have q158 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q140 q157
                                             (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q72 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.left0 ℝ _ q135 q136 q72 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q135 q72)
                                             (@RankCircuits.Cash.Proof.aj ℝ _ _ q136)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                             have q202 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q158 q189 q201 :);
                                             have q203 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q75 q79) q202 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q194 q184 _
                                             (@RankCircuits.Cash.Proof.right0 ℝ _ q72 q184 _ _ q184 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q71 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q184))
                                             (@RankCircuits.Cash.Proof.aj ℝ _ q184 _)) :); have q204 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q47 q203 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q184 _ _ _ _
                                             (@RankCircuits.Cash.Proof.cLeaf ℝ _ q44 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q40 _ _ (@Eq.refl Bool true)) q26) :); (RankCircuits.Cash.Proof.hfalse q204 :)
                                           exact Classical.byContradiction q205)
    have up : B.w k/L.U ≤ B.w k/s.P := by (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1
                                           let q2 := B.w k
                                           let q3 : ℝ := Nat.cast L.U
                                           let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                           let q5 : ℝ := Nat.cast L.V
                                           let q6 := RankCircuits.Cash.Proof.pre s.P 1 RankCircuits.Cash.Proof.eps
                                           have q7 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q8 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 s.P) q7
                                           have q9 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q8 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                           have q10 := @RankCircuits.Cash.Proof.certify _ q4 RankCircuits.Cash.Proof.Kind.ge _ _ _ q9 (And.left (And.right f))
                                           let q11 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
                                           have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q11) rfl
                                           let q13 := RankCircuits.Cash.Proof.pre B.t 1 RankCircuits.Cash.Proof.eps
                                           have q14 := RankCircuits.Cash.Proof.preR q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q13)
                                           have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                                           have q16 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 1 q13))
                                           have q17 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q12 q15 q16
                                           have q18 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                             (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q17
                                           have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q20 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                           have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre q5 1 q13) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q22 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q19 q21 q20
                                           have q23 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q18 q22) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
                                             (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                           have q24 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q23 (And.left (And.right (And.right f)))
                                           have q25 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q20
                                           have q26 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                                           have q27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 s.P) q25 q26
                                           have q28 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q27 (And.left f)
                                           have q29 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q10 q28 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q6 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ _))
                                           have q30 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13)
                                           have q31 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 B.t) q25 q30
                                           have q32 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q31 (And.left (And.right (And.right (And.right f))))
                                           have q33 := RankCircuits.Cash.Proof.preL q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q13)
                                           have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                                           have q35 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q29 q32 q34
                                           have q36 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q24 q35 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                             (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                           have q37 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q10 q36 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q19
                                             (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                           let q38 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                           let q39 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q38
                                           have q40 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q25 (@RankCircuits.Cash.Proof.azr ℝ q4 q39)
                                           have q41 := And.right (And.right (And.right (And.right (And.right f))))
                                           have q42 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q40 (And.right q41)
                                           let q44 := s.P⁻¹
                                           have q46 := fun (q43 : 0 < q44) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q44 _ _ _ _
                                             (@RankCircuits.Cash.Proof.normAtom ℝ _ q44) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q20) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q43
                                           let q48 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                           have q49 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q8 (@RankCircuits.Cash.Proof.azl ℝ q4 q48)
                                           have q51 := fun (q47 : s.P ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q49 q47
                                           have q52 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q4 s.P)
                                           have q54 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q56 := fun (q53 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q48) => have q55 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q53 q28 q54 :);
                                             (RankCircuits.Cash.Proof.hfalse q55 :)
                                           have q57 := Or.resolve_right (Or.imp q46 q51 (And.left (And.right q52))) q56
                                           let q58 := RankCircuits.Cash.Proof.pre q44 1 RankCircuits.Cash.Proof.eps
                                           have q59 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q58)
                                           have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
                                           have q61 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q42 q57 q60
                                           let q62 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                           have q63 := RankCircuits.Cash.Proof.preR q44 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q62)
                                           have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q63) (@Eq.refl Bool true)
                                           have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q2 q6 q58 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ _ _ q58 q58 1
                                             (@RankCircuits.Cash.Proof.epsL ℝ q4 q58))) rfl
                                           let q66 := RankCircuits.Cash.Proof.pre s.P 1 q58
                                           let q67 := RankCircuits.Cash.Proof.pre q2 1 q66
                                           let q68 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q67
                                           let q69 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q44 1 q62)
                                           have q70 := @RankCircuits.Cash.Proof.ajs ℝ q4 q68 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q69)
                                           have q71 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q65 q64 q70
                                           have q72 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q37 q61 q71
                                           let q73 := RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps
                                           have q74 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q73)
                                           have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
                                           have q76 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q4 (q3⁻¹)) q75
                                           have q77 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 q2 q3) q76
                                           have q78 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 q2 s.P) (@RankCircuits.Cash.Proof.normMul ℝ _ q2 q44 q39 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2)
                                             (@RankCircuits.Cash.Proof.normAtom ℝ _ q44) q60)
                                           have q79 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre q2 1 q58) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q80 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q77 (RankCircuits.Cash.Proof.normNeg _ _ _ q78 q79) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                           have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q2 q6 q73 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ _ _ q73 q73 1
                                             (@RankCircuits.Cash.Proof.epsL ℝ q4 q73))) rfl
                                           have q83 := RankCircuits.Cash.Proof.preL s.P _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q58)
                                           have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q83) rfl
                                           let q85 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre s.P 1 q73)
                                           have q86 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q85) q68
                                           have q87 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q82 q84 q86
                                           have q90 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q91 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q90
                                           have q92 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q62)
                                           have q93 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q91 q92
                                           have q95 := fun (q89 : q3 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q93 q89
                                           have q97 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q73)
                                           have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
                                           have q99 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) (@RankCircuits.Cash.Proof.normAtom ℝ q4 (q3⁻¹)) q98
                                           let q100 := RankCircuits.Cash.Proof.pre q3 1 q73
                                           have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q100 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q102 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q99 q101) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                           have q104 := fun (q96 : q3 * q3⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q102 q96
                                           have q105 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q4 q3)
                                           have q106 := Or.imp q95 q104 (And.right (And.right (And.right q105)))
                                           let q108 := RankCircuits.Cash.Proof.pre L.r 1 RankCircuits.Cash.Proof.eps
                                           have q109 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q110 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 L.r) q109
                                           have q111 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q108)
                                           have q112 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q110 q111
                                           have q113 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q112 (And.left q41)
                                           have q114 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q108)
                                           have q115 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 L.r) q25 q114
                                           have q116 := And.left (And.right (And.right (And.right (And.right f))))
                                           have q117 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q115 q116
                                           have q118 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q108) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13)
                                           have q119 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q117 q32 q118
                                           have q120 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q113 q119 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
                                             (@RankCircuits.Cash.Proof.cLeaf ℝ _ q108 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                           have q121 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q120 q29 q17
                                           have q122 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q24 q121 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q11 _ _
                                             (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                             (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                           have q123 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q125 := fun (q107 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q62)) =>
                                             have q124 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q107 q122 q123 :); (RankCircuits.Cash.Proof.hfalse q124 :)
                                           have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q38) rfl
                                           have q127 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q100 RankCircuits.Cash.Proof.eps q100 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q100)
                                           have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q127 (@Eq.refl Bool true)
                                           let q129 := RankCircuits.Cash.Proof.pre q2 1 q100
                                           have q130 := @RankCircuits.Cash.Proof.ajs ℝ q4 q39 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q129)
                                           have q131 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q126 q128 q130
                                           have q132 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q106 q125) q131
                                           have q136 := fun (q134 : s.P = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q49 q134
                                           have q138 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 rfl
                                           have q140 := @RankCircuits.Cash.Proof.normMul ℝ _ s.P q44 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q58) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q66)
                                             (@RankCircuits.Cash.Proof.normAtom ℝ q4 s.P) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q44) q139
                                           have q141 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q66)
                                           have q142 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q140 q138) q141
                                           have q144 := fun (q137 : s.P * q44 = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q142 q137
                                           have q145 := Or.imp q136 q144 (And.right (And.right (And.right q52)))
                                           have q148 := fun (q146 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q48) => have q147 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q146 q28 q54 :);
                                             (RankCircuits.Cash.Proof.hfalse q147 :)
                                           have q149 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q66 RankCircuits.Cash.Proof.eps q66 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q66)
                                           have q150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q149 (@Eq.refl Bool true)
                                           have q151 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q66) q39 q39 q68
                                             (RankCircuits.Cash.Proof.node q68 q39) q126 q150 (@RankCircuits.Cash.Proof.ajs ℝ q4 q39 q68)
                                           have q152 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q145 q148) q151
                                           have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q67) (@Eq.refl Bool true)
                                           have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q38) rfl
                                           let q155 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q67
                                           let q156 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q38
                                           have q157 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q153 q154 (@RankCircuits.Cash.Proof.aj ℝ q4 q155 q156)
                                           have q158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q2 q6 q73 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ _ _ q73 q73 1
                                             (@RankCircuits.Cash.Proof.epsL ℝ q4 q73))) rfl
                                           have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q83) rfl
                                           let q160 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q85
                                           have q161 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q158 q159 (@RankCircuits.Cash.Proof.aj ℝ q4 q160 q155)
                                           have q162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q97) rfl
                                           have q163 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR q2 _ _ _ 1 q63) rfl
                                           let q164 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q129
                                           let q165 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q69
                                           have q166 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q162 q163 (@RankCircuits.Cash.Proof.ajs ℝ q4 q164 q165)
                                           let q167 := RankCircuits.Cash.Proof.node q160 q165
                                           have q168 := @RankCircuits.Cash.Proof.aj ℝ q4 q167 (RankCircuits.Cash.Proof.node q155 q164)
                                           have q169 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q160 q165) (@RankCircuits.Cash.Proof.aj ℝ q4 q155 q164) q168
                                           have q170 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q161 q166 q169
                                           have q172 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q67 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                           let q173 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q67
                                           have q174 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q172 (@RankCircuits.Cash.Proof.aj ℝ q4 q173 q164)
                                           let q175 := RankCircuits.Cash.Proof.node q173 q164
                                           have q176 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q174 (@RankCircuits.Cash.Proof.aj ℝ q4 q175 q156)
                                           have q177 := @RankCircuits.Cash.Proof.aj ℝ q4 q167 (RankCircuits.Cash.Proof.node q175 q156)
                                           have q178 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q176 q177
                                           have q180 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q181 := @RankCircuits.Cash.Proof.right0 ℝ _ q160 q165 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q85) RankCircuits.Cash.Proof.z q165 q180 (@RankCircuits.Cash.Proof.azl ℝ q4 q165)
                                           have q182 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q183 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q67 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q184 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q129 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q185 := @RankCircuits.Cash.Proof.both ℝ _ q68 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q129) q173 q164 q155 RankCircuits.Cash.Proof.z q155 q183 q184 (@RankCircuits.Cash.Proof.azr ℝ q4 q155)
                                           have q186 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q185 q182 (@RankCircuits.Cash.Proof.azr ℝ q4 q155)
                                           have q187 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q181 q186 (@RankCircuits.Cash.Proof.aj ℝ q4 q165 q155)
                                           have q190 := fun (q1 : ¬q2 / q3 ≤ q2 / s.P) => have q81 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q80 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                             have q88 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q28 q81 q87 :); have q133 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q88 q132
                                             (@RankCircuits.Cash.Proof.left1 ℝ _ _ q68 _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ q39 q68 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q68 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q39))
                                             (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q171 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q37 q81 q170 :);
                                             have q179 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q152 q157) q171 q178 :);
                                             have q188 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q133 q179 q187 :);
                                             have q189 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q72 q188 (@RankCircuits.Cash.Proof.both ℝ _ _ q68 q165 q155 _ _ _
                                             (@RankCircuits.Cash.Proof.cLeaf ℝ _ q69 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q67 _ _ (@Eq.refl Bool true)) q20) :); (RankCircuits.Cash.Proof.hfalse q189 :)
                                           exact Classical.byContradiction q190)
    replace this := this.2.trans_le vp
    rw [mul_div_assoc]
    rw [abs_le] at h d ⊢
    constructor <;> linarith only [vp,up,this,h,d]
  · simp [dz,dx,wy,wx,Block.wy,hk] at h ⊢
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q3 := And.right (And.right (And.right (And.right (And.right f))))
     have q8 := fun (q1 : ¬|p k - B.D k| ≤ B.t * B.w k / 2) => have q2 : (0 : ℝ) < B.t := ((And.left (And.right (And.right (And.right f)))) :); have q4 : (0 : ℝ) < (B.w k) := ((And.right q3) :); have q5 : (L.r : ℝ) < 1 := ((And.left q3) :);
       have q6 : ((B.t * B.w k / 2) : ℝ) < (|p k - B.D k|) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination (mul_pos (mul_pos (sub_pos.mpr q2) (sub_pos.mpr q4)) (sub_pos.mpr q5)) + 2 * h + 2 * q6 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q8)

end Good
end ACT.Grid
end OAI.NumberTheory.EllipticRank.Apex
