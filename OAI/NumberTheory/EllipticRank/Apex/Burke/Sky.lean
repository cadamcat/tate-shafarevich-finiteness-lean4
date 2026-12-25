-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Storm

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke
open Die Finset

variable {l m n : ℕ} {I : Type}

/-- Rate-conversion margin. -/
structure Wet (l m n : ℕ) (a b q : ℝ) : Prop where
  q_pos : 0 < q
  q_le : q ≤ 1/10
  n_pos : 0 < n
  plenty : n ≤ q^2 * (l:ℝ)
  high : 1/q ≤ a
  b_pos : 0 < b
  reach : (l:ℝ) * (a+b) ≤ m*b

/-- Parameters: bulk means a on X, b on Y, small q, adequate margin
for the expected bonus. Boundary means: C vertical, D rain
horizontal, U drain horizontal. -/
structure Sky (l m n : ℕ) where
  a : ℝ
  b : ℝ
  q : ℝ
  wet : Wet l m n a b q

namespace Sky
variable (s : Sky l m n)

def C := (1+s.q)*s.a
def D := s.C*s.b/(1+s.C+s.b)
def U := (1+s.C)/s.q

/-- Means chosen for product-law preservation (`Strip.stable`). -/
theorem rates :
    0 < s.C ∧ 0 < s.D ∧ 0 < s.U ∧
    ratio s.D = ratio s.C * ratio s.b ∧
    ratio s.a = ratio s.C * ratio s.U := by
  obtain ⟨qp,ql,_,_,ha,bp,_⟩ := s.wet
  have ap : 0 < s.a := by (set_option backward.isDefEq.respectTransparency false in
                           let qq2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                           have qq3 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre s.a 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq4 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.a) qq3
                           have qq5 := @RankCircuits.Cash.Proof.azl ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre s.a 1 RankCircuits.Cash.Proof.eps))
                           have qq6 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq4 qq5
                           have qq10 := fun (qq8 : 0 < s.q⁻¹) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                             (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) qq8
                           let qq12 := RankCircuits.Cash.Proof.pre s.q 1 RankCircuits.Cash.Proof.eps
                           have qq13 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq14 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.q) qq13
                           have qq15 := @RankCircuits.Cash.Proof.azl ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq12)
                           have qq16 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq14 qq15
                           have qq18 := fun (qq11 : s.q ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq16 qq11
                           have qq19 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ qq2 s.q)
                           have qq21 := @RankCircuits.Cash.Proof.azl ℝ qq2 RankCircuits.Cash.Proof.z
                           have qq22 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq21
                           have qq23 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq12)
                           have qq24 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.q) qq22 qq23
                           have qq25 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq24 qp
                           have qq26 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have qq28 := fun (qq20 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq12)) => have qq27 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq20 qq25 qq26 :);
                             (RankCircuits.Cash.Proof.hfalse qq27 :)
                           have qq29 := Or.resolve_right (Or.imp qq10 qq18 (And.left (And.right qq19))) qq28
                           have qq30 := @RankCircuits.Cash.Proof.epsL ℝ qq2 (RankCircuits.Cash.Proof.pre s.q⁻¹ 1 RankCircuits.Cash.Proof.eps)
                           have qq31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq30 rfl
                           have qq32 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 (s.q⁻¹)) qq31
                           have qq33 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq2 1 s.q) qq32
                           have qq34 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre s.q⁻¹ 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq35 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.a) (RankCircuits.Cash.Proof.normNeg _ _ _ qq33 qq34) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                           have qq36 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq35 ha
                           have qq37 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq29 qq36 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ qq34 (@RankCircuits.Cash.Proof.azl ℝ _ _))
                           have qq38 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre s.a 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have qq40 := fun (qq1 : ¬0 < s.a) => have qq7 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq6 (RankCircuits.Cash.Proof.negLT _ _ _ qq1) :);
                             have qq39 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq7 qq37 qq38 :); (RankCircuits.Cash.Proof.hfalse qq39 :)
                           exact Classical.byContradiction qq40)
  have cp : 0 < s.C := by (set_option backward.isDefEq.respectTransparency false in
                           let qq2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                           have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                           have qq4 := @RankCircuits.Cash.Proof.epsL ℝ qq2 RankCircuits.Cash.Proof.eps
                           have qq5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) qq4 rfl
                           have qq6 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq2 10) qq5
                           have qq7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) qq4 rfl
                           have qq8 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq6 qq7
                           have qq9 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq2 1 10) qq8
                           let qq10 := RankCircuits.Cash.Proof.pre s.q 1 RankCircuits.Cash.Proof.eps
                           have qq11 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq12 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.q) qq11
                           have qq13 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 9⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq10)
                           have qq14 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq9 qq12 qq13
                           have qq15 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq14 ql
                           have qq16 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨10, 0, 0⟩) rfl
                           have qq17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) qq4 rfl
                           have qq18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq10) rfl
                           have qq19 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq10)
                           have qq20 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq17 qq18 qq19
                           have qq21 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq15 qq16 qq20
                           have qq22 := @RankCircuits.Cash.Proof.azl ℝ qq2 RankCircuits.Cash.Proof.z
                           have qq23 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq22
                           have qq24 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq10)
                           have qq25 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.q) qq23 qq24
                           have qq26 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq25 qp
                           have qq27 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨11, 0, 0⟩) rfl
                           have qq28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨11, 0, 0⟩) (⟨11, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq10) rfl
                           have qq29 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq26 qq27 qq28
                           have qq30 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq10 (⟨0, 10, 0⟩) (⟨11, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                           have qq31 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq10)
                           have qq32 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq30 qq31
                           have qq33 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq21 qq29 qq32
                           let qq34 := RankCircuits.Cash.Proof.pre s.a 1 RankCircuits.Cash.Proof.eps
                           have qq35 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq34)
                           have qq36 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.a) qq23 qq35
                           have qq37 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq36 ap
                           have qq38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq34) rfl
                           have qq39 := RankCircuits.Cash.Proof.preL s.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq34)
                           have qq40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq39 rfl
                           have qq41 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq38 qq40 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                           have qq42 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq33 qq37 qq41
                           have qq43 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.q) qq31)
                             (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.a) qq41
                           have qq44 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq45 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre s.q 1 qq34) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq46 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq44 qq45 qq22
                           have qq47 := @RankCircuits.Cash.Proof.azl ℝ qq2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq34) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre s.q 1 qq34)))
                           have qq48 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) (RankCircuits.Cash.Proof.normNeg _ _ _ qq43 qq46) qq47
                           have qq51 := fun (qq1 : ¬0 < C s) => have qq49 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq48 (RankCircuits.Cash.Proof.negLT _ _ _ qq1) :);
                             have qq50 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq42 qq49 qq46 :); (RankCircuits.Cash.Proof.hfalse qq50 :)
                           exact Classical.byContradiction qq51)
  have dp : 0 < s.D := by (set_option backward.isDefEq.respectTransparency false in
                           let qq2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                           let qq3 := 1 + C s + s.b
                           have qq4 := @RankCircuits.Cash.Rules.div_rule ℝ qq2 (C s * s.b) qq3
                           let qq5 := RankCircuits.Cash.Proof.pre s.b 1 RankCircuits.Cash.Proof.eps
                           have qq6 := RankCircuits.Cash.Proof.preL (C s) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq5)
                           have qq7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq6 rfl
                           have qq8 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 (C s)) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.b) qq7
                           let qq9 := RankCircuits.Cash.Proof.pre qq3⁻¹ 1 RankCircuits.Cash.Proof.eps
                           have qq10 := RankCircuits.Cash.Proof.preL s.b _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq9)
                           have qq11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL (C s) _ _ _ 1 qq10) (@Eq.refl Bool true)
                           have qq12 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq8 (@RankCircuits.Cash.Proof.normAtom ℝ _ _) qq11
                           have qq13 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre (C s) 1 (RankCircuits.Cash.Proof.pre s.b 1 qq9)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq14 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans qq4 qq12) qq13
                           have qq15 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq14 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                           have qq17 := @RankCircuits.Cash.Proof.azl ℝ qq2 RankCircuits.Cash.Proof.z
                           have qq18 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq17
                           let qq19 := RankCircuits.Cash.Proof.pre (C s) 1 RankCircuits.Cash.Proof.eps
                           have qq20 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq19)
                           have qq21 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 (C s)) qq18 qq20
                           have qq22 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq21 cp
                           have qq23 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq5)
                           have qq24 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.b) qq18 qq23
                           have qq25 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq24 bp
                           have qq26 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq22 qq25 qq7
                           have qq29 := fun (qq27 : 0 < qq3⁻¹) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                             (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq17) (@RankCircuits.Cash.Proof.azr ℝ _ _)) qq27
                           have qq31 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ _) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 (C s))
                             (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.b) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                           have qq32 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq33 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq34 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq32 qq33 qq17
                           have qq35 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq36 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq34 qq35 qq17
                           have qq37 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) (RankCircuits.Cash.Proof.normNeg _ _ _ qq31 qq36) (@RankCircuits.Cash.Proof.azl ℝ _ _)
                           have qq39 := fun (qq30 : qq3 ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq37 qq30
                           have qq40 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ qq2 qq3)
                           have qq42 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                           have qq43 := @RankCircuits.Cash.Proof.epsL ℝ qq2 RankCircuits.Cash.Proof.eps
                           have qq44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) qq43 rfl
                           have qq45 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq2 10) qq44
                           have qq46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) qq43 rfl
                           have qq47 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq45 qq46
                           have qq48 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq2 1 10) qq47
                           let qq49 := RankCircuits.Cash.Proof.pre s.q 1 RankCircuits.Cash.Proof.eps
                           have qq50 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq51 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.q) qq50
                           have qq52 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 9⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq49)
                           have qq53 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq48 qq51 qq52
                           have qq54 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq53 ql
                           have qq55 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨10, 0, 0⟩) rfl
                           have qq56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) qq43 rfl
                           have qq57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq49) rfl
                           have qq58 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq49)
                           have qq59 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq56 qq57 qq58
                           have qq60 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq54 qq55 qq59
                           have qq61 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq60 qq25 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                           have qq62 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq49)
                           have qq63 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.q) qq18 qq62
                           have qq64 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq63 qp
                           have qq65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq49) rfl
                           have qq66 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq64 qq55 qq65
                           have qq67 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ qq49) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq19)
                           have qq68 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq66 qq22 qq67
                           have qq69 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq61 qq68 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                             (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq49 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                           have qq71 := fun (qq41 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                             ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq5)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq19))) =>
                             have qq70 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq41 qq69 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                             (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq5 _ _ (@Eq.refl Bool true)) qq17) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq19 _ _
                             (@Eq.refl Bool true)) qq17) :); (RankCircuits.Cash.Proof.hfalse qq70 :)
                           have qq72 := Or.resolve_right (Or.imp qq29 qq39 (And.left (And.right qq40))) qq71
                           have qq73 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq26 qq72 qq11
                           have qq75 := fun (qq1 : ¬0 < D s) => have qq16 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq15 (RankCircuits.Cash.Proof.negLT _ _ _ qq1) :);
                             have qq74 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq16 qq73 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) :); (RankCircuits.Cash.Proof.hfalse qq74 :)
                           exact Classical.byContradiction qq75)
  have up : 0 < s.U := by
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have qq4 := @RankCircuits.Cash.Proof.epsL ℝ qq2 RankCircuits.Cash.Proof.eps
     have qq5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) qq4 rfl
     have qq6 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq2 10) qq5
     have qq7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) qq4 rfl
     have qq8 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq6 qq7
     have qq9 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq2 1 10) qq8
     let qq10 := RankCircuits.Cash.Proof.pre s.q 1 RankCircuits.Cash.Proof.eps
     have qq11 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq12 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.q) qq11
     let qq13 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq10
     have qq14 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 9⟩ RankCircuits.Cash.Proof.eps) qq13
     have qq15 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq9 qq12 qq14
     have qq16 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq15 ql
     have qq17 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨10, 0, 0⟩) rfl
     have qq18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) qq4 rfl
     have qq19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq10) rfl
     have qq20 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq10)
     have qq21 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq18 qq19 qq20
     have qq22 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq16 qq17 qq21
     have qq23 := @RankCircuits.Cash.Proof.azl ℝ qq2 RankCircuits.Cash.Proof.z
     have qq24 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq23
     have qq25 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq10)
     have qq26 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.q) qq24 qq25
     have qq27 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq26 qp
     have qq28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq10) rfl
     have qq29 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq27 qq17 qq28
     have qq30 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq10 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
     have qq31 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have qq32 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq30 qq31
     have qq33 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq22 qq29 qq32
     have qq34 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (C s) 1 RankCircuits.Cash.Proof.eps))
     have qq35 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 (C s)) qq24 qq34
     have qq36 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq35 cp
     have qq37 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (C s) 1 RankCircuits.Cash.Proof.eps))
     have qq38 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq33 qq36 qq37
     have qq41 := fun (qq39 : 0 < s.q⁻¹) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
       (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq23) (@RankCircuits.Cash.Proof.azr ℝ _ _)) qq39
     have qq43 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq12 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq13)
     have qq45 := fun (qq42 : s.q ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq43 qq42
     have qq46 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ qq2 s.q)
     have qq48 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq50 := fun (qq47 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge qq13) => have qq49 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq47 qq27 qq48 :); (RankCircuits.Cash.Proof.hfalse qq49 :)
     have qq51 := Or.resolve_right (Or.imp qq41 qq45 (And.left (And.right qq46))) qq50
     let qq52 := RankCircuits.Cash.Proof.pre s.q⁻¹ 1 RankCircuits.Cash.Proof.eps
     have qq53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq52) rfl
     have qq54 := RankCircuits.Cash.Proof.preL (C s) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq52)
     have qq55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq54 rfl
     have qq56 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq52) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (C s) 1 qq52))
     have qq57 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq53 qq55 qq56
     have qq58 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq38 qq51 qq57
     have qq59 := @RankCircuits.Cash.Rules.div_rule ℝ qq2 (1 + C s) s.q
     have qq60 := Eq.trans qq59 (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 (C s)) qq37)
       (@RankCircuits.Cash.Proof.normAtom ℝ _ _) qq57)
     have qq61 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq62 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre (C s) 1 qq52) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq63 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq61 qq62 qq23
     have qq64 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) (RankCircuits.Cash.Proof.normNeg _ _ _ qq60 qq63) (@RankCircuits.Cash.Proof.azl ℝ _ _)
     have qq67 := fun (qq1 : ¬0 < U s) => have qq65 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq64 (RankCircuits.Cash.Proof.negLT _ _ _ qq1) :);
       have qq66 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq58 qq65 qq63 :); (RankCircuits.Cash.Proof.hfalse qq66 :)
     exact Classical.byContradiction qq67)
  simp only [ratio,max_eq_left cp.le,max_eq_left dp.le,max_eq_left bp.le,
    max_eq_left ap.le,max_eq_left up.le]
  refine ⟨cp,dp,up,?_,?_⟩
  · field_simp
    unfold D; field_simp; ring
  · field_simp
    unfold U; field_simp; unfold C; ring

def md := m * s.D
def lc := l * s.C
def slopeD := 1 / (s.q * s.md)
def slopeC := 1 / (s.q * s.lc)
def loss := 8 * s.q * l * s.a

include s in
set_option maxHeartbeats 4000000 in
theorem counts : 0 < (l:ℝ) ∧ 0 < (m:ℝ) := by
  rcases s.wet with ⟨_,_,_,_,_,_,_⟩
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      rename_i qqi1 qqi2 qqi3 qqi4 _ _ _
                      let qq2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                      have qq3 := @RankCircuits.Cash.Proof.normAtom ℝ qq2 (Nat.cast l)
                      have qq4 := @RankCircuits.Cash.Proof.azl ℝ qq2 RankCircuits.Cash.Proof.z
                      have qq5 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq4
                      have qq6 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast l) 1 RankCircuits.Cash.Proof.eps))
                      have qq7 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq3 qq5 qq6
                      have qq8 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq7 (@RankCircuits.Cash.Rules.natNonneg ℝ qq2 l)
                      have qq9 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre (Nat.cast l) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq10 := @RankCircuits.Cash.Proof.azl ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast l) 1 RankCircuits.Cash.Proof.eps))
                      have qq11 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) (RankCircuits.Cash.Proof.normNeg _ _ _ qq3 qq9) qq10
                      let qq13 := RankCircuits.Cash.Proof.pre s.q 2 RankCircuits.Cash.Proof.eps
                      have qq14 := RankCircuits.Cash.Proof.preL (Nat.cast l) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq13)
                      have qq15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq14 rfl
                      let qq17 := RankCircuits.Cash.Proof.pre (Nat.cast l) 1 qq13
                      have qq18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq17) rfl
                      have qq19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                      have qq20 := @RankCircuits.Cash.Proof.epsL ℝ qq2 RankCircuits.Cash.Proof.eps
                      have qq21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) qq20 rfl
                      have qq22 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq2 10) qq21
                      have qq23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) qq20 rfl
                      have qq24 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq22 qq23
                      have qq25 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq2 1 10) qq24
                      let qq26 := RankCircuits.Cash.Proof.pre s.q 1 RankCircuits.Cash.Proof.eps
                      have qq27 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq28 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.q) qq27
                      have qq29 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 9⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq26)
                      have qq30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq25 qq28 qq29
                      have qq31 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq30 qqi2
                      have qq32 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨10, 0, 0⟩) rfl
                      have qq33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) qq20 rfl
                      have qq34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq26) rfl
                      have qq35 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq26)
                      have qq36 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq33 qq34 qq35
                      have qq37 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq31 qq32 qq36
                      have qq38 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.q)
                      have qq39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 1 qq20) rfl
                      have qq40 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq38 qq39
                      have qq41 := RankCircuits.Cash.Proof.preR (Nat.cast l) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq13)
                      have qq42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq41 rfl
                      have qq43 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq40 qq3 qq42
                      have qq44 := @RankCircuits.Cash.Proof.normAtom ℝ qq2 (Nat.cast n)
                      have qq45 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq46 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq43 (RankCircuits.Cash.Proof.normNeg _ _ _ qq44 qq45) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have qq47 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq46 qqi4
                      have qq48 := @RankCircuits.Cash.Proof.azl ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                      have qq49 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ qq2) (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq48
                      have qq50 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq51 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast 0) RankCircuits.Cash.Proof.eps) _ _ qq49 qq50
                      have qq52 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                        ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                      have qq53 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq44 qq51 qq52
                      have qq54 := @RankCircuits.Cash.Proof.sendGap ℝ qq2 ℕ (RankCircuits.Cash.embeddingNat ℝ) 0 n rfl qqi3
                      have qq55 := RankCircuits.Cash.Proof.certify _ _ _ _ qq53 qq54
                      have qq56 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq4
                      have qq57 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq26)
                      have qq58 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.q) qq56 qq57
                      have qq59 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq58 qqi1
                      have qq60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq26) rfl
                      have qq61 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq59 qq32 qq60
                      have qq62 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq55 qq61 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      have qq63 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let qq64 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ qq26
                      have qq65 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq63 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq64)
                      let qq66 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq17
                      have qq67 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq65 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq66 qq64)
                      have qq68 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node qq66 qq64)
                      have qq69 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq67 qq68
                      have qq70 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq47 qq62 qq69
                      have qq71 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq37 qq70 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ qq66 qq66 qq50
                        (@RankCircuits.Cash.Proof.right1 ℝ _ qq66 qq64 _ _ qq66 (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq26 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ qq66)) (@RankCircuits.Cash.Proof.azl ℝ _ qq66))
                      have qq72 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq74 := fun (qq1 : @Not (@LT.lt ℝ _ 0 (Nat.cast l))) => have qq12 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq11 (RankCircuits.Cash.Proof.negLT _ _ _ qq1) :);
                        have qq16 := (RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heq _ _ qq8 qq12 qq9) qq15 :); have qq73 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _
                        (RankCircuits.Cash.Proof.heqMul _ _ _ qq16 qq18) qq71 qq72 :); (RankCircuits.Cash.Proof.hfalse qq73 :)
                      exact Classical.byContradiction qq74)
                   | (set_option backward.isDefEq.respectTransparency false in
                      rename_i qqi1 qqi2 qqi3 qqi4 qqi5 qqi6 qqi7
                      let qq2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                      have qq3 := @RankCircuits.Cash.Proof.normAtom ℝ qq2 (Nat.cast l)
                      have qq4 := @RankCircuits.Cash.Proof.azl ℝ qq2 RankCircuits.Cash.Proof.z
                      have qq5 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq4
                      have qq6 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast l) 1 RankCircuits.Cash.Proof.eps))
                      have qq7 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq3 qq5 qq6
                      have qq8 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq7 (@RankCircuits.Cash.Rules.natNonneg ℝ qq2 l)
                      let qq9 := s.q⁻¹
                      let qq10 := RankCircuits.Cash.Proof.pre qq9 1 RankCircuits.Cash.Proof.eps
                      have qq11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq10) rfl
                      have qq12 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq9) qq11
                      have qq13 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq2 1 s.q) qq12
                      have qq14 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq15 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.a) (RankCircuits.Cash.Proof.normNeg _ _ _ qq13 qq14) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have qq16 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq15 qqi5
                      have qq19 := fun (qq17 : 0 < qq9) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ qq9 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq9) qq5
                        (@RankCircuits.Cash.Proof.azr ℝ _ _)) qq17
                      let qq21 := RankCircuits.Cash.Proof.pre s.q 1 RankCircuits.Cash.Proof.eps
                      have qq22 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq23 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.q) qq22
                      let qq24 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq21
                      have qq25 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq23 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq24)
                      have qq27 := fun (qq20 : s.q ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq25 qq20
                      have qq28 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ qq2 s.q)
                      have qq30 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq4
                      let qq31 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq21
                      have qq32 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.q) qq30 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq31)
                      have qq33 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq32 qqi1
                      have qq34 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq36 := fun (qq29 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge qq24) => have qq35 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq29 qq33 qq34 :); (RankCircuits.Cash.Proof.hfalse qq35 :)
                      have qq37 := Or.resolve_right (Or.imp qq19 qq27 (And.left (And.right qq28))) qq36
                      have qq38 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq16 qq37 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq10 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ _))
                      let qq39 := RankCircuits.Cash.Proof.pre s.b 1 RankCircuits.Cash.Proof.eps
                      let qq40 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq39
                      have qq41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.b) qq30 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq40)
                      have qq42 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq41 qqi6
                      let qq43 := RankCircuits.Cash.Proof.pre s.a 1 RankCircuits.Cash.Proof.eps
                      let qq44 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq43
                      have qq45 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq38 qq42 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq44 qq40)
                      have qq46 := RankCircuits.Cash.Proof.preL (Nat.cast l) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq43)
                      have qq47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq46 rfl
                      have qq48 := RankCircuits.Cash.Proof.preL (Nat.cast l) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq39)
                      have qq49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq48 rfl
                      have qq50 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq47 qq49 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have qq51 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq8 qq45 qq50
                      have qq52 := @RankCircuits.Cash.Proof.normAtom ℝ qq2 (Nat.cast m)
                      have qq53 := RankCircuits.Cash.Proof.preL (Nat.cast m) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq39)
                      have qq54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq53 rfl
                      have qq55 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq52 (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.b) qq54
                      have qq56 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq3 (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ qq44 qq40 _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.a) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.b)
                        (@RankCircuits.Cash.Proof.aj ℝ qq2 qq44 qq40)) qq50
                      have qq57 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre (Nat.cast l) 1 qq43) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq58 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre (Nat.cast l) 1 qq39) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq59 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq57 qq58 qq4
                      let qq60 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast m) 1 qq39)
                      let qq61 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast l) 1 qq43)
                      have qq62 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq61 qq60) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast l) 1 qq39))
                      have qq63 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq60 qq61) qq62
                      have qq64 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq55 (RankCircuits.Cash.Proof.normNeg _ _ _ qq56 qq59) qq63
                      have qq65 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq64 qqi7
                      have qq66 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast m) 1 RankCircuits.Cash.Proof.eps))
                      have qq67 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq52 qq5 qq66
                      have qq68 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq67 (@RankCircuits.Cash.Rules.natNonneg ℝ qq2 m)
                      have qq69 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre (Nat.cast m) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq70 := @RankCircuits.Cash.Proof.azl ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast m) 1 RankCircuits.Cash.Proof.eps))
                      have qq71 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) (RankCircuits.Cash.Proof.normNeg _ _ _ qq52 qq69) qq70
                      have qq74 := @RankCircuits.Cash.Proof.epsR ℝ qq2 (RankCircuits.Cash.Proof.pre (Nat.cast m) 1 qq39)
                      have qq75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq74 rfl
                      let qq77 := RankCircuits.Cash.Proof.pre s.q 2 RankCircuits.Cash.Proof.eps
                      have qq78 := RankCircuits.Cash.Proof.preL s.a _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq77)
                      have qq79 := RankCircuits.Cash.Proof.preL (Nat.cast l) _ _ _ 1 qq78
                      have qq80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq79 rfl
                      have qq81 := RankCircuits.Cash.Proof.preL s.b _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq77)
                      have qq82 := RankCircuits.Cash.Proof.preL (Nat.cast l) _ _ _ 1 qq81
                      have qq83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq82 rfl
                      let qq84 := RankCircuits.Cash.Proof.pre (Nat.cast l) 1 (RankCircuits.Cash.Proof.pre s.a 1 qq77)
                      let qq85 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq84
                      let qq86 := RankCircuits.Cash.Proof.pre (Nat.cast l) 1 (RankCircuits.Cash.Proof.pre s.b 1 qq77)
                      let qq87 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq86
                      have qq88 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq80 qq83 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq85 qq87)
                      have qq90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq84) (@Eq.refl Bool true)
                      have qq91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq86) (@Eq.refl Bool true)
                      have qq92 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq84) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq86)
                      have qq93 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq90 qq91 qq92
                      have qq94 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                      have qq95 := @RankCircuits.Cash.Proof.epsL ℝ qq2 RankCircuits.Cash.Proof.eps
                      have qq96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) qq95 rfl
                      have qq97 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq2 10) qq96
                      have qq98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) qq95 rfl
                      have qq99 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq97 qq98
                      have qq100 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq2 1 10) qq99
                      have qq101 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 9⟩ RankCircuits.Cash.Proof.eps) qq24
                      have qq102 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq100 qq23 qq101
                      have qq103 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq102 qqi2
                      have qq104 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨100, 0, 0⟩) rfl
                      have qq105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) qq95 rfl
                      have qq106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq21) rfl
                      let qq107 := RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ qq21
                      have qq108 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq107
                      have qq109 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq105 qq106 qq108
                      have qq110 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq103 qq104 qq109
                      have qq111 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.q)
                      have qq112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 1 qq95) rfl
                      have qq113 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq111 qq112
                      have qq114 := RankCircuits.Cash.Proof.preR (Nat.cast l) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq77)
                      have qq115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq114 rfl
                      have qq116 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq113 qq3 qq115
                      have qq117 := @RankCircuits.Cash.Proof.normAtom ℝ qq2 (Nat.cast n)
                      let qq118 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps
                      have qq119 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq118 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq120 := RankCircuits.Cash.Proof.normNeg _ _ _ qq117 qq119
                      have qq121 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq116 qq120 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have qq122 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq121 qqi4
                      have qq123 := RankCircuits.Cash.Proof.preR s.a _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq77)
                      have qq124 := RankCircuits.Cash.Proof.preL (Nat.cast l) _ _ _ 1 qq123
                      have qq125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq124 rfl
                      have qq126 := RankCircuits.Cash.Proof.preL s.q _ _ _ 2 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq10)
                      have qq127 := RankCircuits.Cash.Proof.preL (Nat.cast l) _ _ _ 1 qq126
                      have qq128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq127 (@Eq.refl Bool true)
                      let qq129 := RankCircuits.Cash.Proof.pre (Nat.cast l) 1 (RankCircuits.Cash.Proof.pre s.q 2 qq10)
                      have qq130 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq85 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq129)
                      have qq131 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq125 qq128 qq130
                      have qq132 := RankCircuits.Cash.Proof.preR s.a _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq118)
                      have qq133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq132 rfl
                      have qq134 := RankCircuits.Cash.Proof.preR qq9 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq118)
                      have qq135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq134 rfl
                      let qq136 := RankCircuits.Cash.Proof.pre s.a 1 qq118
                      let qq137 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq136
                      let qq138 := RankCircuits.Cash.Proof.pre qq9 1 qq118
                      let qq139 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq138
                      have qq140 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq133 qq135 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq137 qq139)
                      have qq141 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq131 qq140 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have qq142 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq122 qq16 qq141
                      have qq143 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq110 qq142 (@RankCircuits.Cash.Proof.both ℝ _ _ qq107 _ _ _ _ _
                        (@RankCircuits.Cash.Proof.right0 ℝ _ qq85 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ qq85) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.right1 ℝ _ qq139 qq137 qq107 _ _
                        (@RankCircuits.Cash.Proof.aj ℝ _ qq107 qq137) (@RankCircuits.Cash.Proof.aj ℝ _ qq139 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      have qq144 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq143 qq16 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ qq44 _ _ _ _
                        (@RankCircuits.Cash.Proof.aj ℝ _ _ qq44) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      have qq145 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨10, 0, 0⟩) rfl
                      have qq146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) qq95 rfl
                      have qq147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq21) rfl
                      have qq148 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq21)
                      have qq149 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq146 qq147 qq148
                      have qq150 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq103 qq145 qq149
                      have qq151 := RankCircuits.Cash.Proof.preL s.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq10)
                      have qq152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) qq151 rfl
                      let qq153 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq10
                      let qq154 := RankCircuits.Cash.Proof.pre s.q 1 qq10
                      let qq155 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq154
                      have qq156 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq11 qq152 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq153 qq155)
                      have qq157 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq150 qq37 qq156
                      have qq158 := @RankCircuits.Cash.Proof.azl ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                      have qq159 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ qq2) (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq158
                      have qq160 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq161 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast 0) RankCircuits.Cash.Proof.eps) _ _ qq159 qq160
                      have qq162 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq118) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                      have qq163 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq117 qq161 qq162
                      have qq164 := @RankCircuits.Cash.Proof.sendGap ℝ qq2 ℕ (RankCircuits.Cash.embeddingNat ℝ) 0 n rfl qqi3
                      have qq165 := RankCircuits.Cash.Proof.certify _ _ _ _ qq163 qq164
                      have qq166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq39) rfl
                      have qq167 := RankCircuits.Cash.Proof.preR s.b _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq118)
                      have qq168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq167 rfl
                      have qq169 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq166 qq168 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                      have qq170 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq165 qq42 qq169
                      have qq171 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq157 qq170 (@RankCircuits.Cash.Proof.both ℝ _ qq153 qq155 _ _ _ _ _
                        (@RankCircuits.Cash.Proof.aj ℝ _ qq153 _) (@RankCircuits.Cash.Proof.aj ℝ _ qq155 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      have qq172 := RankCircuits.Cash.Proof.preR s.q _ _ _ 2 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq10)
                      have qq173 := RankCircuits.Cash.Proof.preR (Nat.cast l) _ _ _ 1 qq172
                      have qq174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq173 (@Eq.refl Bool true)
                      have qq175 := RankCircuits.Cash.Proof.preL qq9 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq118)
                      have qq176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq175 rfl
                      let qq177 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq138
                      have qq178 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq129) qq177
                      have qq179 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq174 qq176 qq178
                      have qq180 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq37 qq122 qq179
                      let qq181 := RankCircuits.Cash.Proof.pre s.b 1 qq21
                      have qq182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq181) rfl
                      have qq183 := RankCircuits.Cash.Proof.preR s.b _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq21)
                      have qq184 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq183 rfl
                      have qq185 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq33 qq42 qq184
                      have qq186 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq185 qq145 qq182
                      have qq187 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq33 qq33 qq112
                      have qq188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq77) rfl
                      have qq189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 2 1 qq95) rfl
                      let qq190 := RankCircuits.Cash.Proof.pre s.q 3 RankCircuits.Cash.Proof.eps
                      have qq191 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq77) (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq190)
                      have qq192 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq188 qq189 qq191
                      have qq193 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq187 qq150 qq192
                      have qq194 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨1000, 0, 0⟩) rfl
                      have qq195 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq77) rfl
                      have qq196 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1000, 0, 0⟩) (⟨0, 10000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq190) rfl
                      let qq197 := RankCircuits.Cash.Proof.leaf ⟨0, 10000, 0⟩ qq190
                      have qq198 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1000, 0, 0⟩ qq77) qq197
                      have qq199 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq195 qq196 qq198
                      have qq200 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq193 qq194 qq199
                      have qq201 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq186 qq200 (@RankCircuits.Cash.Proof.right0 ℝ _ _ qq197 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                        (@RankCircuits.Cash.Proof.aj ℝ _ _ qq197))
                      have qq202 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq180 qq201 (@RankCircuits.Cash.Proof.both ℝ _ _ qq177 _ qq197 _ _ _
                        (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ qq177 qq197) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      have qq203 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq171 qq202 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                        (@RankCircuits.Cash.Proof.left0 ℝ _ qq155 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ qq155 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      have qq204 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let qq205 := RankCircuits.Cash.Proof.pre s.b 1 qq118
                      let qq206 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq205
                      have qq207 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq204 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq206)
                      have qq208 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq129 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let qq209 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ qq181) (RankCircuits.Cash.Proof.leaf ⟨1000, 0, 0⟩ qq77)
                      have qq210 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq208 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq209)
                      have qq211 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq207 qq210 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq206 qq209)
                      let qq212 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq85
                      let qq213 := RankCircuits.Cash.Proof.node qq212 qq44
                      let qq214 := RankCircuits.Cash.Proof.node qq206 qq209
                      have qq215 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq211 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq213 qq214)
                      have qq216 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq138 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq217 := @RankCircuits.Cash.Proof.right0 ℝ _ qq177 qq197 qq139 RankCircuits.Cash.Proof.z qq197 qq216 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq197)
                      let qq218 := RankCircuits.Cash.Proof.node qq155 qq197
                      have qq219 := @RankCircuits.Cash.Proof.right1 ℝ _ qq155 (RankCircuits.Cash.Proof.node qq177 qq197) qq139 qq197 qq218 qq217 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq155 qq197)
                      have qq220 := @RankCircuits.Cash.Proof.ajs ℝ qq2 qq107 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq39)
                      let qq221 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq39) qq107
                      have qq222 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq220 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq221 qq137)
                      let qq223 := RankCircuits.Cash.Proof.node qq221 qq137
                      have qq224 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq219 qq222 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq218 qq223)
                      have qq225 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq215 qq224 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have qq226 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq144 qq203 qq225
                      have qq229 := fun (qq227 : s.q = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq25 qq227
                      have qq231 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq154 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq151 rfl
                      have qq233 := @RankCircuits.Cash.Proof.normMul ℝ _ s.q qq9 qq31 qq153 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq154) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.q) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq9) qq232
                      have qq234 := RankCircuits.Cash.Proof.normNeg _ _ _ qq233 qq231
                      have qq235 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq154)
                      have qq236 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq234 qq235
                      have qq238 := fun (qq230 : s.q * qq9 = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq236 qq230
                      have qq239 := Or.imp qq229 qq238 (And.right (And.right (And.right qq28)))
                      have qq242 := fun (qq240 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq qq24) => have qq241 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq240 qq33 qq34 :); (RankCircuits.Cash.Proof.hfalse qq241 :)
                      have qq243 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) qq95 rfl
                      have qq244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq154) (@Eq.refl Bool true)
                      let qq245 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ qq154
                      have qq246 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ RankCircuits.Cash.Proof.eps) qq245
                      have qq247 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq243 qq244 qq246
                      have qq248 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left qq239 qq242) qq247
                      have qq249 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 2 1 qq95) rfl
                      have qq250 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq187 qq33 qq249
                      have qq251 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨10000, 0, 0⟩) rfl
                      have qq252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq190) rfl
                      have qq253 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq250 qq251 qq252
                      have qq254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq10) rfl
                      have qq255 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq175 rfl
                      let qq256 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq10
                      have qq257 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq254 qq255 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq256 qq139)
                      have qq258 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq37 qq165 qq257
                      let qq259 := RankCircuits.Cash.Proof.leaf ⟨10000, 0, 0⟩ qq190
                      let qq260 := RankCircuits.Cash.Proof.node qq139 qq259
                      have qq261 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq139 qq259) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq256 qq260)
                      have qq262 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq258 qq253 qq261
                      have qq263 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq248 qq262 (@RankCircuits.Cash.Proof.both ℝ _ _ qq245 qq256 qq260 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ qq256)
                        (@RankCircuits.Cash.Proof.aj ℝ _ qq245 qq260) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      have qq264 := RankCircuits.Cash.Proof.preR s.b _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq77)
                      have qq265 := RankCircuits.Cash.Proof.preL (Nat.cast l) _ _ _ 1 qq264
                      have qq266 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq265 rfl
                      have qq267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq167 rfl
                      let qq268 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq205
                      have qq269 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq266 qq267 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq87 qq268)
                      have qq270 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq122 qq42 qq269
                      have qq271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq21) rfl
                      have qq272 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 1 qq95) rfl
                      have qq273 := @RankCircuits.Cash.Proof.ajs ℝ qq2 qq31 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq77)
                      have qq274 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq271 qq272 qq273
                      have qq275 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq33 qq150 qq274
                      have qq276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨100, 0, 0⟩) (⟨0, 1000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq77) rfl
                      have qq277 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq21) rfl
                      let qq278 := RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ qq77
                      let qq279 := RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ qq21
                      have qq280 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq276 qq277 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq278 qq279)
                      have qq281 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq275 qq104 qq280
                      have qq282 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq39) rfl
                      have qq283 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) qq183 rfl
                      have qq284 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq282 qq283 (@RankCircuits.Cash.Proof.ajs ℝ _ qq40 _)
                      have qq285 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq150 qq42 qq284
                      let qq286 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq181
                      let qq287 := RankCircuits.Cash.Proof.node qq286 qq278
                      let qq288 := RankCircuits.Cash.Proof.node qq40 qq279
                      have qq289 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq286 qq278) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq40 qq279) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq287 qq288)
                      have qq290 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq285 qq281 qq289
                      have qq291 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq43) rfl
                      have qq292 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq10) rfl
                      let qq293 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq43
                      have qq294 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq291 qq292 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq293 qq153)
                      have qq295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq132 rfl
                      have qq296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq134 rfl
                      let qq297 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq136
                      have qq298 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq295 qq296 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq297 qq177)
                      have qq299 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq293 qq153) (RankCircuits.Cash.Proof.node qq177 qq297)
                      have qq300 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq294 qq298 qq299
                      have qq301 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq165 qq16 qq300
                      have qq302 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq290 qq301 (@RankCircuits.Cash.Proof.both ℝ _ qq287 qq288 _ _ _ _ _
                        (@RankCircuits.Cash.Proof.right1 ℝ _ qq293 qq153 qq287 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ qq287 qq153) (@RankCircuits.Cash.Proof.aj ℝ _ qq293 _)) (@RankCircuits.Cash.Proof.right1 ℝ _ qq177 qq297 qq288 _ _
                        (@RankCircuits.Cash.Proof.aj ℝ _ qq288 qq297) (@RankCircuits.Cash.Proof.aj ℝ _ qq177 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                      let qq303 := RankCircuits.Cash.Proof.node qq153 qq268
                      have qq304 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq268 qq153) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq303 qq287)
                      let qq305 := RankCircuits.Cash.Proof.node qq303 qq287
                      have qq306 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq304 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq293 qq305)
                      let qq307 := RankCircuits.Cash.Proof.node qq288 qq297
                      let qq308 := RankCircuits.Cash.Proof.node qq87 qq307
                      have qq309 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq87 qq307) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq177 qq308)
                      have qq310 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq293 qq305) (RankCircuits.Cash.Proof.node qq177 qq308)
                      have qq311 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq306 qq309 qq310
                      have qq312 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq270 qq302 qq311
                      have qq313 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ RankCircuits.Cash.Proof.eps) qq293
                      have qq314 := @RankCircuits.Cash.Proof.right0 ℝ _ qq153 qq268 qq256 RankCircuits.Cash.Proof.z qq268 qq204 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq268)
                      let qq315 := RankCircuits.Cash.Proof.node qq268 qq287
                      have qq316 := @RankCircuits.Cash.Proof.right0 ℝ _ qq303 qq287 qq256 qq268 qq315 qq314 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq268 qq287)
                      let qq317 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ RankCircuits.Cash.Proof.eps) qq293
                      have qq318 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq313 qq316 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq317 qq315)
                      have qq319 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq216 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq259)
                      let qq320 := RankCircuits.Cash.Proof.node qq245 qq259
                      have qq321 := @RankCircuits.Cash.Proof.left1 ℝ _ qq245 qq260 qq177 qq259 qq320 qq319 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq245 qq259)
                      have qq322 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq321 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq320 qq308)
                      have qq323 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq318 qq322 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      have qq324 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq263 qq312 qq323
                      have qq325 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 RankCircuits.Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                      have qq326 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq85 (RankCircuits.Cash.Proof.leaf
                        ⟨0, 10, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z qq85 qq325 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq85)
                      have qq327 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq328 := @RankCircuits.Cash.Proof.both ℝ _ qq212 qq44 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ RankCircuits.Cash.Proof.eps) qq293 qq85 RankCircuits.Cash.Proof.z qq85 qq326 qq327
                        (@RankCircuits.Cash.Proof.azr ℝ qq2 qq85)
                      have qq329 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq205 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have qq330 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq181 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                      have qq331 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq77 (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
                      have qq332 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq330 qq331 qq4
                      have qq333 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq329 qq332 qq4
                      have qq334 := @RankCircuits.Cash.Proof.both ℝ _ qq213 qq214 qq317 qq315 qq85 RankCircuits.Cash.Proof.z qq85 qq328 qq333 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq85)
                      have qq335 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq154 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                      have qq336 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq190 (⟨0, 10000, 0⟩) (⟨10000, 0, 0⟩) rfl
                      have qq337 := @RankCircuits.Cash.Proof.both ℝ _ qq155 qq197 qq245 qq259 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq335 qq336 qq4
                      have qq338 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq339 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq21 (⟨0, 100, 0⟩) (⟨100, 0, 0⟩) rfl
                      have qq340 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq338 qq339 qq4
                      have qq341 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq136 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have qq342 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq340 qq341 qq4
                      have qq343 := @RankCircuits.Cash.Proof.right1 ℝ _ qq87 qq307 qq223 RankCircuits.Cash.Proof.z qq87 qq342 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq87)
                      have qq344 := @RankCircuits.Cash.Proof.both ℝ _ qq218 qq223 qq320 qq308 RankCircuits.Cash.Proof.z qq87 qq87 qq337 qq343 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq87)
                      have qq345 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq334 qq344 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq85 qq87)
                      have qq346 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq226 qq324 qq345
                      have qq348 := fun (qq1 : @Not (@LT.lt ℝ _ 0 (Nat.cast m))) => have qq72 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq71 (RankCircuits.Cash.Proof.negLT _ _ _ qq1) :);
                        have qq73 := (RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heq _ _ qq68 qq72 qq69) qq54 :); have qq76 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq65 (RankCircuits.Cash.Proof.heqMul _ _ _ qq73 qq75)
                        (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ qq61 _ (@RankCircuits.Cash.Proof.left1 ℝ _ qq61 qq60 _ _ qq61 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ qq61))
                        (@RankCircuits.Cash.Proof.aj ℝ _ qq61 _)) :); have qq89 := (RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heq _ _ qq51 qq76 qq59) qq88 :);
                        have qq347 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ qq89 qq93) qq346 (@RankCircuits.Cash.Proof.both ℝ _ _ _ qq85 qq87 _ _ _
                        (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq84 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq86 _ _ (@Eq.refl Bool true)) qq4) :); (RankCircuits.Cash.Proof.hfalse qq347 :)
                      exact Classical.byContradiction qq348))

set_option maxHeartbeats 4000000 in
/-- Rain increments approximately cover exit vertical decrements
in mean. -/
theorem funding : (1+s.q)*s.lc ≤ (1-s.q)*s.md + s.loss := by
  obtain ⟨q,ql,_,_,ha,bp,pay⟩ := s.wet
  have cp := s.rates.1
  have w : 1+s.C+s.b ≤ (1+2*s.q)*(s.a+s.b) := by (set_option backward.isDefEq.respectTransparency false in
                                                  have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  let qq3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                  let qq4 := RankCircuits.Cash.Proof.pre s.a 1 RankCircuits.Cash.Proof.eps
                                                  have qq5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq4) rfl
                                                  have qq6 := RankCircuits.Cash.Proof.preL s.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq4)
                                                  have qq7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq6 rfl
                                                  have qq8 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq5 qq7 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                  have qq9 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                                    (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.a) qq8
                                                  have qq10 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) qq9 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                    (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                  have qq11 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq10 (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.b) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                    (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                  let qq12 := RankCircuits.Cash.Proof.pre s.q 1 RankCircuits.Cash.Proof.eps
                                                  have qq13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq12) rfl
                                                  have qq14 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq3 2) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.q) qq13
                                                  have qq15 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq12)
                                                  have qq16 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) qq14 qq15
                                                  let qq17 := RankCircuits.Cash.Proof.pre s.b 1 RankCircuits.Cash.Proof.eps
                                                  have qq18 := RankCircuits.Cash.Proof.preL s.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq17)
                                                  have qq19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq18 rfl
                                                  have qq20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq6 rfl
                                                  have qq21 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq19 qq20 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                  have qq22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq17) rfl
                                                  let qq23 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq17
                                                  have qq24 := @RankCircuits.Cash.Proof.aj ℝ qq3 qq23 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq4)
                                                  have qq25 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq22 qq5 qq24
                                                  let qq26 := RankCircuits.Cash.Proof.pre s.q 1 qq4
                                                  let qq27 := RankCircuits.Cash.Proof.pre s.q 1 qq17
                                                  have qq28 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq23 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq4)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                    ⟨2, 0, 0⟩ qq26) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq27))
                                                  have qq29 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq25 qq21 qq28
                                                  have qq30 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq16 (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.a)
                                                    (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.b) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) qq29
                                                  have qq31 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have qq32 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have qq33 := @RankCircuits.Cash.Proof.azl ℝ qq3 RankCircuits.Cash.Proof.z
                                                  have qq34 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq31 qq32 qq33
                                                  have qq35 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq26 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                  have qq36 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq27 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                  have qq37 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq35 qq36 qq33
                                                  have qq38 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq34 qq37 qq33
                                                  have qq39 := @RankCircuits.Cash.Proof.azr ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                  have qq40 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq31 qq39
                                                  have qq41 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq40 qq32 qq39
                                                  have qq42 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq26 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  let qq43 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq26
                                                  let qq44 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq27
                                                  have qq45 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq42 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq43 qq44)
                                                  have qq46 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node qq43 qq44)
                                                  have qq47 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq41 qq45 qq46
                                                  have qq48 := RankCircuits.Cash.Proof.normSub (1 + C s + s.b) _ _ _ _ qq11 (RankCircuits.Cash.Proof.normNeg _ _ _ qq30 qq38) qq47
                                                  have qq50 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq3) qq33
                                                  have qq51 := @RankCircuits.Cash.Proof.azr ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq12)
                                                  have qq52 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.q) qq50 qq51
                                                  have qq53 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq52 q
                                                  have qq54 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.b) qq50 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq23)
                                                  have qq55 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq54 bp
                                                  have qq56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq18 rfl
                                                  have qq57 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq53 qq55 qq56
                                                  have qq58 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl
                                                  have qq59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq27) rfl
                                                  have qq60 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq57 qq58 qq59
                                                  have qq62 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have qq63 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.q) qq62
                                                  have qq64 := @RankCircuits.Cash.Proof.azl ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq12)
                                                  have qq65 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq3) qq63 qq64
                                                  have qq67 := fun (qq61 : s.q = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq65 qq61
                                                  let qq69 := RankCircuits.Cash.Proof.pre s.q⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                  have qq70 := RankCircuits.Cash.Proof.preL s.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq69)
                                                  have qq71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq70 rfl
                                                  have qq72 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.q) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 (s.q⁻¹)) qq71
                                                  let qq73 := RankCircuits.Cash.Proof.pre s.q 1 qq69
                                                  have qq74 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have qq75 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) (RankCircuits.Cash.Proof.normNeg _ _ _ qq72 qq74) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                  have qq77 := fun (qq68 : s.q * s.q⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq75 qq68
                                                  have qq78 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ qq3 s.q)
                                                  have qq79 := Or.imp qq67 qq77 (And.right (And.right (And.right qq78)))
                                                  have qq81 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have qq83 := fun (qq80 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq12)) =>
                                                    have qq82 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq80 qq53 qq81 :); (RankCircuits.Cash.Proof.hfalse qq82 :)
                                                  have qq84 := @RankCircuits.Cash.Proof.epsL ℝ qq3 RankCircuits.Cash.Proof.eps
                                                  have qq85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq84 rfl
                                                  have qq86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq73) (@Eq.refl Bool true)
                                                  have qq87 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq73)
                                                  have qq88 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq85 qq86 qq87
                                                  have qq89 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left qq79 qq83) qq88
                                                  have qq90 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have qq91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq69) rfl
                                                  have qq92 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 (s.q⁻¹)) qq91
                                                  have qq93 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq3 1 s.q) qq92
                                                  have qq94 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.a) (RankCircuits.Cash.Proof.normNeg _ _ _ qq93 qq90) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                  have qq95 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq94 ha
                                                  have qq96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq70 rfl
                                                  have qq97 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq73) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq26)
                                                  have qq98 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq96 qq7 qq97
                                                  have qq99 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq53 qq95 qq98
                                                  have qq100 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq89 qq99 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ qq74
                                                    (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                  have qq101 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq60 qq100 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
                                                    (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                  have qq103 := fun (qq1 : ¬1 + C s + s.b ≤ (1 + 2 * s.q) * (s.a + s.b)) => have qq49 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq48
                                                    (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq102 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq49 qq101
                                                    (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.both ℝ _ qq43 qq44 _ _ _ _ _
                                                    (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq26 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq27 _ _ (@Eq.refl Bool true)) qq33) qq33) :);
                                                    (RankCircuits.Cash.Proof.hfalse qq102 :)
                                                  exact Classical.byContradiction qq103)
  have h : s.lc ≤ (1+2*s.q)*s.md := by
    unfold lc md D
    rw [←mul_div_assoc,←mul_div_assoc,
      le_div_iff₀ (show 0 < 1+s.C+s.b by positivity)]
    calc
      _ ≤ l*s.C*((1+2*s.q)*(s.a+s.b)) := by gcongr
      _ ≤ _ := by (set_option backward.isDefEq.respectTransparency false in
                   have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                   let qq3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                   let qq4 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast l) 1 RankCircuits.Cash.Proof.eps
                   have qq5 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have qq7 := @RankCircuits.Cash.Proof.normAtom ℝ qq3 (Nat.cast m)
                   have qq8 := @RankCircuits.Cash.Proof.azl ℝ qq3 RankCircuits.Cash.Proof.z
                   have qq9 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq3) qq8
                   have qq10 := @RankCircuits.Cash.Proof.azr ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast m) 1 RankCircuits.Cash.Proof.eps))
                   have qq11 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq7 qq9 qq10
                   have qq12 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq11 (@RankCircuits.Cash.Rules.natNonneg ℝ qq3 m)
                   have qq13 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq3) qq8
                   have qq14 := @RankCircuits.Cash.Proof.azr ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (C s) 1 RankCircuits.Cash.Proof.eps))
                   have qq15 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 (C s)) qq13 qq14
                   have qq16 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq15 cp
                   let qq17 := RankCircuits.Cash.Proof.pre s.b 1 RankCircuits.Cash.Proof.eps
                   let qq18 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq17
                   have qq19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.b) qq13 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq18)
                   have qq20 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq19 bp
                   have qq21 := RankCircuits.Cash.Proof.preL (C s) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq17)
                   have qq22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq21 rfl
                   have qq23 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq16 qq20 qq22
                   have qq24 := @RankCircuits.Cash.Proof.epsL ℝ qq3 (RankCircuits.Cash.Proof.pre (C s) 1 qq17)
                   have qq25 := RankCircuits.Cash.Proof.preL (Nat.cast m) _ _ _ 1 qq24
                   have qq26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq25 rfl
                   have qq27 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq12 qq23 qq26
                   let qq28 := RankCircuits.Cash.Proof.pre s.q 1 RankCircuits.Cash.Proof.eps
                   have qq29 := @RankCircuits.Cash.Proof.azr ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq28)
                   have qq30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.q) qq13 qq29
                   have qq31 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq30 q
                   have qq32 := @RankCircuits.Cash.Proof.normAtom ℝ qq3 (Nat.cast l)
                   have qq33 := RankCircuits.Cash.Proof.preR (C s) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq4)
                   have qq34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq33 rfl
                   have qq35 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq32 (@RankCircuits.Cash.Proof.normAtom ℝ qq3 (C s)) qq34
                   have qq36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq28) rfl
                   have qq37 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq3 2) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.q) qq36
                   have qq38 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq28)
                   have qq39 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) qq37 qq38
                   let qq40 := RankCircuits.Cash.Proof.pre s.a 1 RankCircuits.Cash.Proof.eps
                   have qq41 := RankCircuits.Cash.Proof.preL s.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq40)
                   have qq42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq41 rfl
                   have qq43 := RankCircuits.Cash.Proof.preL s.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq17)
                   have qq44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq43 rfl
                   have qq45 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq42 qq44 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                   have qq46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq40) rfl
                   have qq47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq17) rfl
                   let qq48 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq40
                   have qq49 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq46 qq47 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq48 qq18)
                   let qq50 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre s.q 1 qq17)
                   let qq51 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre s.q 1 qq40)
                   have qq52 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq48 qq50) (RankCircuits.Cash.Proof.node qq51 qq18)
                   have qq53 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq3 qq48 qq50) (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq18 qq51) qq52
                   have qq54 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq49 qq45 qq53
                   have qq55 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq39 (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ qq18 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.b)
                     (@RankCircuits.Cash.Proof.aj ℝ _ _ qq18)) qq54
                   have qq56 := RankCircuits.Cash.Proof.preR s.b _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq4)
                   have qq57 := RankCircuits.Cash.Proof.preR s.q _ _ _ 1 (RankCircuits.Cash.Proof.preL (C s) _ _ _ 1 qq56)
                   have qq58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) qq57 (@Eq.refl Bool true)
                   have qq59 := RankCircuits.Cash.Proof.preL (Nat.cast l) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq40)
                   have qq60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL (C s) _ _ _ 1 qq59) rfl
                   let qq61 := RankCircuits.Cash.Proof.pre (Nat.cast l) 1 qq40
                   let qq62 := RankCircuits.Cash.Proof.pre (C s) 1 qq61
                   let qq63 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq62
                   let qq64 := RankCircuits.Cash.Proof.pre s.b 1 qq4
                   let qq65 := RankCircuits.Cash.Proof.pre (C s) 1 qq64
                   let qq66 := RankCircuits.Cash.Proof.pre s.q 1 qq65
                   let qq67 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq66
                   have qq68 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq60 qq58 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq63 qq67)
                   have qq69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL (C s) _ _ _ 1 qq56) rfl
                   have qq70 := RankCircuits.Cash.Proof.preR s.q _ _ _ 1 (RankCircuits.Cash.Proof.preL (C s) _ _ _ 1 qq59)
                   have qq71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) qq70 (@Eq.refl Bool true)
                   let qq72 := RankCircuits.Cash.Proof.pre s.q 1 qq62
                   let qq73 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq72
                   let qq74 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq65
                   have qq75 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq71 qq69 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq73 qq74)
                   have qq76 := @RankCircuits.Cash.Proof.ajs ℝ qq3 (RankCircuits.Cash.Proof.node qq67 qq63) (RankCircuits.Cash.Proof.node qq73 qq74)
                   have qq77 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq68 qq75 qq76
                   have qq78 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq35 qq55 qq77
                   let qq79 := RankCircuits.Cash.Proof.pre (Nat.cast m) 1 (RankCircuits.Cash.Proof.pre (C s) 1 qq17)
                   have qq80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq79) (@Eq.refl Bool true)
                   have qq81 := RankCircuits.Cash.Proof.preL s.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq79)
                   have qq82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq81 (@Eq.refl Bool true)
                   let qq83 := RankCircuits.Cash.Proof.pre s.q 1 qq79
                   let qq84 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq83
                   have qq85 := @RankCircuits.Cash.Proof.ajs ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq79) qq84
                   have qq86 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq80 qq82 qq85
                   have qq87 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq39 (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ _ _ _ qq7 (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ _ qq18 _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 (C s))
                     (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.b) qq22) qq26) qq86
                   have qq88 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq83 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                   have qq89 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   let qq90 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq79
                   have qq91 := @RankCircuits.Cash.Proof.both ℝ _ qq84 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq79) (RankCircuits.Cash.Proof.leaf
                     ⟨0, 2, 0⟩ qq83) qq90 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq88 qq89 qq8
                   have qq92 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq78 (RankCircuits.Cash.Proof.normNeg _ _ _ qq87 qq91) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ qq90 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ qq73 qq74 _ _ _
                     (@RankCircuits.Cash.Proof.ajs ℝ _ qq73 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq74)) (@RankCircuits.Cash.Proof.left0 ℝ _ qq67 qq63 qq90 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ qq67 qq90)
                     (@RankCircuits.Cash.Proof.aj ℝ _ _ qq63)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                   have qq94 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨1, 0, 1⟩) rfl
                   have qq95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq65) (@Eq.refl Bool true)
                   have qq96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq83) (@Eq.refl Bool true)
                   have qq97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq72) (@Eq.refl Bool true)
                   let qq98 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq83
                   let qq99 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq72
                   have qq100 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq96 qq97 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq98 qq99)
                   let qq101 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq65
                   have qq102 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq98 qq99) qq101
                   have qq103 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq100 qq95 qq102
                   have qq104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq62) (@Eq.refl Bool true)
                   have qq105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq66) (@Eq.refl Bool true)
                   have qq106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq79) (@Eq.refl Bool true)
                   let qq107 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq66
                   let qq108 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq79
                   have qq109 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq105 qq106 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq107 qq108)
                   let qq110 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq62
                   have qq111 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq107 qq108) qq110
                   have qq112 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq109 qq104 qq111
                   have qq113 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq103 qq112 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                   have qq115 := RankCircuits.Cash.Proof.preB s.q _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq79)
                   have qq116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq115 (@Eq.refl Bool true)
                   have qq117 := @RankCircuits.Cash.Proof.preB ℝ _ s.q RankCircuits.Cash.Proof.eps qq62 qq62 1 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq62)
                   have qq118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq117 (@Eq.refl Bool true)
                   let qq119 := RankCircuits.Cash.Proof.pre s.q 2 qq79
                   let qq120 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq119
                   let qq121 := RankCircuits.Cash.Proof.pre s.q 2 qq62
                   let qq122 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq121
                   have qq123 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq116 qq118 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq120 qq122)
                   have qq124 := @RankCircuits.Cash.Proof.preL ℝ _ s.q RankCircuits.Cash.Proof.eps qq65 qq65 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq65)
                   have qq125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq124 (@Eq.refl Bool true)
                   have qq126 := @RankCircuits.Cash.Proof.ajs ℝ qq3 (RankCircuits.Cash.Proof.node qq122 qq120) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq66)
                   have qq127 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq123 qq125 qq126
                   have qq128 := RankCircuits.Cash.Proof.preL s.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq62)
                   have qq129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq128 (@Eq.refl Bool true)
                   have qq130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) qq81 rfl
                   have qq131 := RankCircuits.Cash.Proof.preB s.q _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq65)
                   have qq132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq131 (@Eq.refl Bool true)
                   let qq133 := RankCircuits.Cash.Proof.pre s.q 2 qq65
                   let qq134 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq133
                   let qq135 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq83
                   have qq136 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq132 qq130 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq134 qq135)
                   have qq137 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq135 qq134) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq72)
                   have qq138 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq136 qq129 qq137
                   have qq139 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq127 qq138 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                   have qq141 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨20, 0, 0⟩) rfl
                   have qq142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨20, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq72) rfl
                   have qq143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨20, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq83) rfl
                   have qq144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq133) (@Eq.refl Bool true)
                   let qq145 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq83
                   let qq146 := RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ qq133
                   have qq147 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq143 qq144 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq145 qq146)
                   have qq148 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq145 qq146) (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ qq72)
                   have qq149 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq147 qq142 qq148
                   have qq150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨20, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq66) rfl
                   have qq151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq121) (@Eq.refl Bool true)
                   have qq152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq119) (@Eq.refl Bool true)
                   let qq153 := RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ qq121
                   let qq154 := RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ qq119
                   have qq155 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq151 qq152 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq153 qq154)
                   let qq156 := RankCircuits.Cash.Proof.node qq153 qq154
                   have qq157 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ qq66) qq156
                   have qq158 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq150 qq155 qq157
                   have qq159 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq149 qq158 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                   have qq161 := @RankCircuits.Cash.Proof.azr ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq4)
                   have qq162 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq32 qq9 qq161
                   have qq163 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq162 (@RankCircuits.Cash.Rules.natNonneg ℝ qq3 l)
                   have qq164 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have qq166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq72) rfl
                   have qq167 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq65) rfl
                   let qq168 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq72
                   let qq169 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq65
                   have qq170 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq166 qq167 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq168 qq169)
                   have qq171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq66) rfl
                   have qq172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq62) rfl
                   let qq173 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq66
                   let qq174 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq62
                   have qq175 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq171 qq172 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq173 qq174)
                   let qq176 := RankCircuits.Cash.Proof.node qq173 qq174
                   have qq177 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq168 qq169) qq176
                   have qq178 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq170 qq175 qq177
                   have qq180 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl
                   have qq181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq83) rfl
                   have qq182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq81 rfl
                   have qq183 := @RankCircuits.Cash.Proof.hmul ℝ _ RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq28) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq79)
                     (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq83) qq31 qq27 qq182
                   have qq184 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq183 qq180 qq181
                   let qq185 := RankCircuits.Cash.Proof.node qq84 qq168
                   have qq186 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq3 qq84 qq168) (@RankCircuits.Cash.Proof.aj ℝ qq3 qq185 qq169)
                   have qq187 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq185 qq169) qq176
                   have qq188 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq186 qq187
                   have qq190 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq72 (⟨10, 0, 0⟩) (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) rfl
                   have qq191 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq83 (⟨0, 10, 0⟩) (⟨2, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                   let qq192 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ qq83
                   have qq193 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq191 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq192 qq146)
                   let qq194 := RankCircuits.Cash.Proof.node qq192 qq146
                   let qq195 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ qq72
                   have qq196 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq193 qq190 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq194 qq195)
                   let qq197 := RankCircuits.Cash.Proof.node qq194 qq195
                   have qq198 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq196 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq197 qq169)
                   have qq199 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq66 (⟨10, 0, 0⟩) (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) rfl
                   let qq200 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ qq66
                   have qq201 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq199 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq200 qq174)
                   let qq202 := RankCircuits.Cash.Proof.node qq200 qq174
                   have qq203 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq201 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq202 qq156)
                   have qq204 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq197 qq169) (RankCircuits.Cash.Proof.node qq202 qq156)
                   have qq205 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq198 qq203 qq204
                   have qq207 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                   have qq208 := @RankCircuits.Cash.Proof.epsL ℝ qq3 RankCircuits.Cash.Proof.eps
                   have qq209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) qq208 rfl
                   have qq210 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq3 10) qq209
                   have qq211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) qq208 rfl
                   have qq212 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) qq210 qq211
                   have qq213 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq3 1 10) qq212
                   have qq214 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have qq215 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.q) qq214
                   let qq216 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq28
                   have qq217 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 9⟩ RankCircuits.Cash.Proof.eps) qq216
                   have qq218 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq213 qq215 qq217
                   have qq219 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq218 ql
                   have qq220 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨10, 0, 0⟩) rfl
                   have qq221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) qq208 rfl
                   have qq222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq28) rfl
                   have qq223 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq28)
                   have qq224 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq221 qq222 qq223
                   have qq225 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq219 qq220 qq224
                   have qq226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq65) rfl
                   have qq227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq83) (@Eq.refl Bool true)
                   have qq228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq72) (@Eq.refl Bool true)
                   have qq229 := @RankCircuits.Cash.Proof.mulR ℝ _ qq98 qq99 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq98 qq99 (RankCircuits.Cash.Proof.node qq98 qq99) qq227 qq228
                     (@RankCircuits.Cash.Proof.aj ℝ qq3 qq98 qq99)
                   have qq230 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq229 qq226 qq102
                   have qq231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq62) rfl
                   have qq232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq66) (@Eq.refl Bool true)
                   have qq233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq79) rfl
                   have qq234 := @RankCircuits.Cash.Proof.mulR ℝ _ qq107 qq108 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq107 qq108 (RankCircuits.Cash.Proof.node qq107 qq108) qq232 qq233
                     (@RankCircuits.Cash.Proof.aj ℝ qq3 qq107 qq108)
                   have qq235 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq234 qq231 qq111
                   have qq236 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq230 qq235 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                   have qq237 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 1⟩) (⟨0, 5, 0⟩) qq124 rfl
                   have qq238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) qq115 rfl
                   have qq239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) qq117 rfl
                   let qq240 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ qq119
                   let qq241 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq121
                   have qq242 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq238 qq239 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq240 qq241)
                   let qq243 := RankCircuits.Cash.Proof.node qq241 qq240
                   let qq244 := RankCircuits.Cash.Proof.leaf ⟨0, 5, 0⟩ qq66
                   have qq245 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq242 qq237 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq243 qq244)
                   have qq246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 1⟩) (⟨0, 5, 0⟩) qq128 rfl
                   have qq247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) qq131 rfl
                   have qq248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨0, 1, 1⟩) (⟨5, 0, 0⟩) qq81 rfl
                   let qq249 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq133
                   let qq250 := RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ qq83
                   have qq251 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq247 qq248 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq249 qq250)
                   let qq252 := RankCircuits.Cash.Proof.node qq250 qq249
                   let qq253 := RankCircuits.Cash.Proof.leaf ⟨0, 5, 0⟩ qq72
                   have qq254 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq251 qq246 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq252 qq253)
                   have qq255 := @RankCircuits.Cash.Proof.ajs ℝ qq3 (RankCircuits.Cash.Proof.node qq244 qq243) (RankCircuits.Cash.Proof.node qq252 qq253)
                   have qq256 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq245 qq254 qq255
                   have qq257 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq72 (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) (⟨0, 4, 0⟩) rfl
                   have qq258 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq83 (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                   let qq259 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ qq83
                   have qq260 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq258 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq259 qq249)
                   let qq261 := RankCircuits.Cash.Proof.node qq259 qq249
                   let qq262 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ qq72
                   have qq263 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq260 qq257 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq261 qq262)
                   have qq264 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq261 qq262) qq101
                   have qq265 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq263 qq264
                   have qq266 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq66 (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) (⟨0, 4, 0⟩) rfl
                   let qq267 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ qq66
                   have qq268 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq266 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq267 qq108)
                   let qq269 := RankCircuits.Cash.Proof.node qq267 qq108
                   have qq270 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq268 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq269 qq110)
                   have qq271 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq269 qq110) qq243
                   have qq272 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq270 qq271
                   have qq273 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq265 qq272 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                   have qq274 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq236 qq256 qq273
                   have qq276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq65) rfl
                   have qq277 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq72) rfl
                   have qq278 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq83) rfl
                   have qq279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨2, 0, 0⟩) (⟨0, 20, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq133) rfl
                   let qq280 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ qq83
                   let qq281 := RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ qq133
                   have qq282 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq278 qq279 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq280 qq281)
                   let qq283 := RankCircuits.Cash.Proof.node qq280 qq281
                   let qq284 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ qq72
                   have qq285 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq282 qq277 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq283 qq284)
                   have qq286 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq283 qq284) qq74
                   have qq287 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq285 qq276 qq286
                   have qq288 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq62) rfl
                   have qq289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq66) rfl
                   have qq290 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq79) rfl
                   let qq291 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ qq66
                   have qq292 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq289 qq290 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq291 qq90)
                   let qq293 := RankCircuits.Cash.Proof.node qq291 qq90
                   have qq294 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq292 qq288 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq293 qq63)
                   have qq295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨2, 0, 0⟩) (⟨0, 20, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq121) rfl
                   have qq296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨2, 0, 0⟩) (⟨20, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq119) rfl
                   let qq297 := RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ qq121
                   let qq298 := RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ qq119
                   have qq299 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq295 qq296 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq297 qq298)
                   have qq300 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq293 qq63) (RankCircuits.Cash.Proof.node qq297 qq298)
                   have qq301 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq294 qq299 qq300
                   have qq302 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq287 qq301 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                   have qq304 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq83 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                   have qq305 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq133 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
                   have qq306 := @RankCircuits.Cash.Proof.both ℝ _ qq192 qq146 qq280 qq281 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq304 qq305 qq8
                   have qq307 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq72 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                   have qq308 := @RankCircuits.Cash.Proof.both ℝ _ qq194 qq195 qq283 qq284 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq306 qq307 qq8
                   have qq309 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have qq310 := @RankCircuits.Cash.Proof.both ℝ _ qq197 qq169 (RankCircuits.Cash.Proof.node qq283 qq284) qq74 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq308 qq309 qq8
                   have qq311 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq66 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                   have qq312 := @RankCircuits.Cash.Proof.right0 ℝ _ qq291 qq90 qq200 RankCircuits.Cash.Proof.z qq90 qq311 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq90)
                   have qq313 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have qq314 := @RankCircuits.Cash.Proof.both ℝ _ qq200 qq174 qq293 qq63 qq90 RankCircuits.Cash.Proof.z qq90 qq312 qq313 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq90)
                   have qq315 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq121 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
                   have qq316 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq119 (⟨0, 20, 0⟩) (⟨20, 0, 0⟩) rfl
                   have qq317 := @RankCircuits.Cash.Proof.both ℝ _ qq153 qq154 qq297 qq298 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq315 qq316 qq8
                   have qq318 := @RankCircuits.Cash.Proof.both ℝ _ qq202 qq156 (RankCircuits.Cash.Proof.node qq293 qq63) (RankCircuits.Cash.Proof.node qq297 qq298) qq90 RankCircuits.Cash.Proof.z qq90 qq314 qq317
                     (@RankCircuits.Cash.Proof.azr ℝ qq3 qq90)
                   have qq319 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq310 qq318 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq90)
                   have qq324 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨12, 0, 0⟩) rfl
                   have qq325 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) (⟨12, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq28) rfl
                   have qq326 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq31 qq324 qq325
                   have qq327 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq28 (⟨0, 10, 0⟩) (⟨12, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                   have qq328 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq327 qq38
                   have qq329 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq225 qq326 qq328
                   have qq330 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq329 qq27 qq86
                   have qq331 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq83) rfl
                   have qq332 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq79) rfl
                   have qq333 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq83) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq79)
                   have qq334 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq331 qq332 qq333
                   have qq335 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq330 qq94 qq334
                   have qq336 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.a) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.b) (@RankCircuits.Cash.Proof.aj ℝ qq3 qq48 qq18)
                   have qq337 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq59 rfl
                   have qq338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq56 rfl
                   have qq339 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq337 qq338 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                   have qq340 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq32 qq336 qq339
                   have qq341 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have qq342 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have qq343 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq341 qq342 qq8
                   have qq344 := RankCircuits.Cash.Proof.normNeg _ _ _ qq340 qq343
                   have qq345 := RankCircuits.Cash.Proof.preL (Nat.cast m) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq17)
                   have qq346 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq345 rfl
                   have qq347 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq7 (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.b) qq346
                   let qq348 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast m) 1 qq17)
                   let qq349 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq61
                   have qq350 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq64) (RankCircuits.Cash.Proof.node qq349 qq348)
                   have qq351 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq348 qq349) qq350
                   have qq352 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq347 qq344 qq351
                   have qq353 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq352 pay
                   have qq354 := RankCircuits.Cash.Proof.preB s.b _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq4)
                   have qq355 := RankCircuits.Cash.Proof.preL (Nat.cast m) _ _ _ 1 (RankCircuits.Cash.Proof.preL (C s) _ _ _ 1 qq354)
                   have qq356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 1 qq355) rfl
                   have qq357 := RankCircuits.Cash.Proof.preL s.b _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq61)
                   have qq358 := RankCircuits.Cash.Proof.preL (Nat.cast m) _ _ _ 1 (RankCircuits.Cash.Proof.preL (C s) _ _ _ 1 qq357)
                   have qq359 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 1 qq358) rfl
                   have qq360 := RankCircuits.Cash.Proof.preL (C s) _ _ _ 1 (RankCircuits.Cash.Proof.preB s.b _ _ _ 1 1 qq208)
                   have qq361 := RankCircuits.Cash.Proof.preB (Nat.cast m) _ _ _ 1 1 qq360
                   have qq362 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 1 qq361) rfl
                   have qq363 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq359 qq362 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                   have qq364 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq356 qq363 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                   have qq365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) qq355 rfl
                   have qq366 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) qq358 rfl
                   have qq367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) qq361 rfl
                   let qq368 := RankCircuits.Cash.Proof.pre (Nat.cast m) 1 (RankCircuits.Cash.Proof.pre (C s) 1 (RankCircuits.Cash.Proof.pre s.b 1 qq61))
                   let qq369 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq368
                   let qq370 := RankCircuits.Cash.Proof.pre (Nat.cast m) 2 (RankCircuits.Cash.Proof.pre (C s) 1 (RankCircuits.Cash.Proof.pre s.b 2 RankCircuits.Cash.Proof.eps))
                   let qq371 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq370
                   have qq372 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq366 qq367 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq369 qq371)
                   let qq373 := RankCircuits.Cash.Proof.pre (Nat.cast m) 1 (RankCircuits.Cash.Proof.pre (C s) 1 (RankCircuits.Cash.Proof.pre s.b 2 qq4))
                   let qq374 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq373
                   have qq375 := @RankCircuits.Cash.Proof.ajs ℝ qq3 qq374 (RankCircuits.Cash.Proof.node qq369 qq371)
                   have qq376 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq365 qq372 qq375
                   let qq377 := RankCircuits.Cash.Proof.pre s.q 1 qq373
                   let qq378 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq377
                   let qq379 := RankCircuits.Cash.Proof.node qq371 qq378
                   have qq380 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq378 qq371) (@RankCircuits.Cash.Proof.aj ℝ qq3 qq369 qq379)
                   let qq381 := RankCircuits.Cash.Proof.pre s.q 1 qq368
                   let qq382 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq381
                   let qq383 := RankCircuits.Cash.Proof.pre s.q 1 qq370
                   let qq384 := RankCircuits.Cash.Proof.node qq382 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq383)
                   have qq385 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq369 qq379) (RankCircuits.Cash.Proof.node qq384 qq374)
                   have qq386 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq380 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq384 qq374) qq385
                   have qq387 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq364 qq376 qq386
                   have qq388 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq335 qq353 qq387
                   have qq389 := @RankCircuits.Cash.Proof.epsL ℝ qq3 (RankCircuits.Cash.Proof.pre s.q⁻¹ 1 RankCircuits.Cash.Proof.eps)
                   have qq390 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq389 rfl
                   have qq391 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 (s.q⁻¹)) qq390
                   have qq392 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq3 1 s.q) qq391
                   have qq393 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 (RankCircuits.Cash.Proof.pre s.q⁻¹ 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have qq394 := RankCircuits.Cash.Proof.normNeg _ _ _ qq392 qq393
                   have qq395 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.a) qq394 (@RankCircuits.Cash.Proof.aj ℝ _ qq48 _)
                   have qq396 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq395 ha
                   have qq399 := fun (qq397 : 0 < s.q⁻¹) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 (s.q⁻¹)) qq9
                     (@RankCircuits.Cash.Proof.azr ℝ _ _)) qq397
                   have qq401 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq3) qq215 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq216)
                   have qq403 := fun (qq400 : s.q ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq401 qq400
                   have qq404 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ qq3 s.q)
                   have qq406 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have qq408 := fun (qq405 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge qq216) => have qq407 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq405 qq31 qq406 :); (RankCircuits.Cash.Proof.hfalse qq407 :)
                   have qq409 := Or.resolve_right (Or.imp qq399 qq403 (And.left (And.right qq404))) qq408
                   have qq410 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq409 qq20 (@RankCircuits.Cash.Proof.aj ℝ _ _ qq18)
                   have qq411 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq396 qq410 (@RankCircuits.Cash.Proof.left1 ℝ _ qq48 _ _ qq18 _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ qq18 _ _ qq18
                     (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ qq18)) (@RankCircuits.Cash.Proof.aj ℝ qq3 qq48 qq18))
                   have qq413 := RankCircuits.Cash.Proof.preB s.b _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq4)
                   have qq414 := RankCircuits.Cash.Proof.preR (Nat.cast m) _ _ _ 1 (RankCircuits.Cash.Proof.preR (C s) _ _ _ 1 qq413)
                   have qq415 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR s.q _ _ _ 1 qq414) rfl
                   have qq416 := RankCircuits.Cash.Proof.preB (Nat.cast l) _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq40)
                   have qq417 := RankCircuits.Cash.Proof.preR (C s) _ _ _ 1 (RankCircuits.Cash.Proof.preL s.b _ _ _ 1 qq416)
                   have qq418 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR s.q _ _ _ 1 qq417) rfl
                   have qq419 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq415 qq418 (@RankCircuits.Cash.Proof.ajs ℝ _ qq378 _)
                   have qq420 := RankCircuits.Cash.Proof.preB (Nat.cast l) _ _ _ 1 1 qq208
                   have qq421 := RankCircuits.Cash.Proof.preR (C s) _ _ _ 1 (RankCircuits.Cash.Proof.preB s.b _ _ _ 1 1 qq420)
                   have qq422 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq421 rfl
                   have qq423 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq419 qq422 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                   have qq424 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) qq414 rfl
                   have qq425 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR s.q _ _ _ 1 qq421) (@Eq.refl Bool true)
                   let qq426 := RankCircuits.Cash.Proof.pre (C s) 1 (RankCircuits.Cash.Proof.pre s.b 2 (RankCircuits.Cash.Proof.pre (Nat.cast l) 2 RankCircuits.Cash.Proof.eps))
                   let qq427 := RankCircuits.Cash.Proof.pre s.q 1 qq426
                   let qq428 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq427
                   have qq429 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq425 qq424 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq428 qq374)
                   have qq430 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq417 rfl
                   let qq431 := RankCircuits.Cash.Proof.node qq374 qq428
                   let qq432 := RankCircuits.Cash.Proof.pre (C s) 1 (RankCircuits.Cash.Proof.pre s.b 1 (RankCircuits.Cash.Proof.pre (Nat.cast l) 2 qq40))
                   have qq433 := @RankCircuits.Cash.Proof.ajs ℝ qq3 qq431 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq432)
                   have qq434 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq429 qq430 qq433
                   have qq435 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq423 qq434 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                   have qq436 := RankCircuits.Cash.Proof.preR s.b _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq61)
                   have qq437 := RankCircuits.Cash.Proof.preR (Nat.cast m) _ _ _ 1 (RankCircuits.Cash.Proof.preR (C s) _ _ _ 1 qq436)
                   have qq438 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR s.q _ _ _ 1 qq437) rfl
                   have qq439 := RankCircuits.Cash.Proof.preB (Nat.cast l) _ _ _ 1 1 (RankCircuits.Cash.Proof.preB s.a _ _ _ 1 1 qq208)
                   have qq440 := RankCircuits.Cash.Proof.preR s.q _ _ _ 1 (RankCircuits.Cash.Proof.preR (C s) _ _ _ 1 qq439)
                   have qq441 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq440 rfl
                   have qq442 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq438 qq441 (@RankCircuits.Cash.Proof.aj ℝ _ qq382 _)
                   have qq443 := RankCircuits.Cash.Proof.preB (Nat.cast l) _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq40)
                   have qq444 := RankCircuits.Cash.Proof.preR (C s) _ _ _ 1 (RankCircuits.Cash.Proof.preR s.b _ _ _ 1 qq443)
                   have qq445 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq444 rfl
                   have qq446 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq442 qq445 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                   have qq447 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) qq437 rfl
                   have qq448 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR s.q _ _ _ 1 qq444) (@Eq.refl Bool true)
                   let qq449 := RankCircuits.Cash.Proof.pre s.q 1 qq432
                   let qq450 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq449
                   have qq451 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq448 qq447 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq450 qq369)
                   have qq452 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (RankCircuits.Cash.Proof.preR (C s) _ _ _ 1 qq439) rfl
                   let qq453 := RankCircuits.Cash.Proof.pre (C s) 1 (RankCircuits.Cash.Proof.pre (Nat.cast l) 2 (RankCircuits.Cash.Proof.pre s.a 2 RankCircuits.Cash.Proof.eps))
                   let qq454 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq453
                   have qq455 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq369 qq450) qq454
                   have qq456 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq451 qq452 qq455
                   have qq457 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq446 qq456 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                   have qq458 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq449 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                   let qq459 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq449
                   have qq460 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq458 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq369 qq459)
                   let qq461 := RankCircuits.Cash.Proof.node qq369 qq459
                   let qq462 := RankCircuits.Cash.Proof.node qq454 qq378
                   have qq463 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq460 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq378 qq454) (@RankCircuits.Cash.Proof.aj ℝ qq3 qq461 qq462)
                   let qq464 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq426
                   let qq465 := RankCircuits.Cash.Proof.node qq461 qq462
                   have qq466 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq463 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq464 qq465)
                   have qq467 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq432 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                   let qq468 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq432
                   have qq469 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq467 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq468 qq431)
                   let qq470 := RankCircuits.Cash.Proof.pre s.q 1 qq453
                   let qq471 := RankCircuits.Cash.Proof.node qq382 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq470)
                   let qq472 := RankCircuits.Cash.Proof.node qq468 qq431
                   have qq473 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq469 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq471 qq472)
                   have qq474 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq464 qq465) (RankCircuits.Cash.Proof.node qq471 qq472)
                   have qq475 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq466 qq473 qq474
                   have qq476 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq435 qq457 qq475
                   have qq478 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq421 rfl
                   have qq479 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR s.q _ _ _ 1 qq414) rfl
                   have qq480 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR s.q _ _ _ 1 qq417) rfl
                   let qq481 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq377
                   let qq482 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq449
                   have qq483 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq479 qq480 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq481 qq482)
                   let qq484 := RankCircuits.Cash.Proof.node qq482 qq481
                   let qq485 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq426
                   have qq486 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq483 qq478 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq484 qq485)
                   have qq487 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq417 rfl
                   have qq488 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR s.q _ _ _ 1 qq421) rfl
                   have qq489 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) qq414 rfl
                   let qq490 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq427
                   let qq491 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq373
                   have qq492 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq488 qq489 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq490 qq491)
                   let qq493 := RankCircuits.Cash.Proof.node qq491 qq490
                   let qq494 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq432
                   have qq495 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq492 qq487 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq493 qq494)
                   have qq496 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq485 qq484) (RankCircuits.Cash.Proof.node qq494 qq493)
                   have qq497 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq486 qq495 qq496
                   have qq498 := RankCircuits.Cash.Proof.preR (C s) _ _ _ 1 (RankCircuits.Cash.Proof.preB s.b _ _ _ 1 1 qq208)
                   have qq499 := RankCircuits.Cash.Proof.preB (Nat.cast m) _ _ _ 1 1 qq498
                   have qq500 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR s.q _ _ _ 1 qq499) (@Eq.refl Bool true)
                   have qq501 := RankCircuits.Cash.Proof.preL (Nat.cast m) _ _ _ 1 (RankCircuits.Cash.Proof.preR (C s) _ _ _ 1 qq357)
                   have qq502 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR s.q _ _ _ 1 qq501) (@Eq.refl Bool true)
                   have qq503 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq500 qq502 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                   have qq504 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR s.q _ _ _ 1 qq437) rfl
                   have qq505 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq440 rfl
                   let qq506 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq381
                   let qq507 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq470
                   have qq508 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq504 qq505 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq506 qq507)
                   have qq509 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq381 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                   let qq510 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq383
                   let qq511 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq381
                   let qq512 := RankCircuits.Cash.Proof.node qq507 qq510
                   have qq513 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq509 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq507 qq510) (@RankCircuits.Cash.Proof.aj ℝ qq3 qq511 qq512)
                   have qq514 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq508 qq503 qq513
                   have qq515 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq444 rfl
                   have qq516 := RankCircuits.Cash.Proof.preL (Nat.cast m) _ _ _ 1 (RankCircuits.Cash.Proof.preR (C s) _ _ _ 1 qq354)
                   have qq517 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq516 (@Eq.refl Bool true)
                   have qq518 := @RankCircuits.Cash.Proof.mulL ℝ _ qq349 qq348 qq101 qq494 qq491 (RankCircuits.Cash.Proof.node qq494 qq491) qq515 qq517 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq494 qq491)
                   have qq519 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq514 qq518 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                   have qq520 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq501 rfl
                   have qq521 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR s.q _ _ _ 1 qq516) (@Eq.refl Bool true)
                   have qq522 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) qq499 rfl
                   let qq523 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq370
                   have qq524 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq521 qq522 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq481 qq523)
                   let qq525 := RankCircuits.Cash.Proof.node qq523 qq481
                   let qq526 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq368
                   have qq527 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq524 qq520 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq525 qq526)
                   have qq528 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (RankCircuits.Cash.Proof.preR (C s) _ _ _ 1 qq439) rfl
                   have qq529 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR s.q _ _ _ 1 qq444) rfl
                   have qq530 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) qq437 rfl
                   have qq531 := @RankCircuits.Cash.Proof.mulR ℝ _ qq107 qq108 qq349 qq482 qq526 (RankCircuits.Cash.Proof.node qq526 qq482) qq529 qq530 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq482 qq526)
                   let qq532 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ qq453
                   have qq533 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq526 qq482) qq532
                   have qq534 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq531 qq528 qq533
                   have qq535 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq368 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                   let qq536 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq368
                   have qq537 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq535 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq536 qq482)
                   let qq538 := RankCircuits.Cash.Proof.node qq532 qq481
                   have qq539 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq3 qq532 qq481) (@RankCircuits.Cash.Proof.aj ℝ qq3 qq523 qq538)
                   have qq540 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq536 qq482) (RankCircuits.Cash.Proof.node qq523 qq538)
                   have qq541 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq537 qq539 qq540
                   have qq542 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq534 qq527 qq541
                   have qq543 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq519 qq542 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                   have qq544 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq449 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                   let qq545 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq449
                   have qq546 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq544 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq536 qq545)
                   have qq547 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq377 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                   let qq548 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq377
                   have qq549 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq547 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq532 qq548)
                   let qq550 := RankCircuits.Cash.Proof.node qq532 qq548
                   have qq551 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq549 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq523 qq550)
                   let qq552 := RankCircuits.Cash.Proof.node qq536 qq545
                   let qq553 := RankCircuits.Cash.Proof.node qq523 qq550
                   have qq554 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq546 qq551 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq552 qq553)
                   have qq555 := @RankCircuits.Cash.Proof.aj ℝ qq3 qq485 (RankCircuits.Cash.Proof.node qq552 qq553)
                   have qq556 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq554 qq555
                   have qq557 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq432 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
                   have qq558 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq373 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                   let qq559 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq373
                   have qq560 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq558 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq559 qq490)
                   let qq561 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq432
                   let qq562 := RankCircuits.Cash.Proof.node qq559 qq490
                   have qq563 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq557 qq560 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq561 qq562)
                   have qq564 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq511 qq512) (RankCircuits.Cash.Proof.node qq561 qq562)
                   have qq565 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq563 qq564
                   have qq566 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq556 qq565 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                   have qq567 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq497 qq543 qq566
                   have qq569 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq426 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                   have qq570 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq368 (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) rfl
                   have qq571 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq449 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                   have qq572 := @RankCircuits.Cash.Proof.both ℝ _ qq369 qq459 qq536 qq545 qq526 RankCircuits.Cash.Proof.z qq526 qq570 qq571 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq526)
                   have qq573 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq453 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                   have qq574 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq377 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                   have qq575 := @RankCircuits.Cash.Proof.both ℝ _ qq454 qq378 qq532 qq548 RankCircuits.Cash.Proof.z qq481 qq481 qq573 qq574 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq481)
                   have qq576 := @RankCircuits.Cash.Proof.right1 ℝ _ qq523 qq550 qq462 qq481 qq525 qq575 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq523 qq481)
                   have qq577 := @RankCircuits.Cash.Proof.both ℝ _ qq461 qq462 qq552 qq553 qq526 qq525 (RankCircuits.Cash.Proof.node qq526 qq525) qq572 qq576 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq526 qq525)
                   have qq578 := @RankCircuits.Cash.Proof.azl ℝ qq3 (RankCircuits.Cash.Proof.node qq526 qq525)
                   have qq579 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq569 qq577 qq578
                   have qq580 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq432 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have qq581 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq373 (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) rfl
                   have qq582 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq427 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have qq583 := @RankCircuits.Cash.Proof.both ℝ _ qq374 qq428 qq559 qq490 qq491 RankCircuits.Cash.Proof.z qq491 qq581 qq582 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq491)
                   have qq584 := @RankCircuits.Cash.Proof.both ℝ _ qq468 qq431 qq561 qq562 RankCircuits.Cash.Proof.z qq491 qq491 qq580 qq583 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq491)
                   have qq585 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq381 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                   have qq586 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq470 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have qq587 := @RankCircuits.Cash.Proof.right0 ℝ _ qq507 qq510 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq470) RankCircuits.Cash.Proof.z qq510 qq586 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq510)
                   have qq588 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq585 qq587 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq506 qq510)
                   have qq589 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node qq506 qq510) qq491
                   have qq590 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq588 qq584 qq589
                   have qq591 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq579 qq590 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                   have qq593 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq368 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                   have qq594 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq370 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                   have qq595 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq377 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have qq596 := @RankCircuits.Cash.Proof.both ℝ _ qq371 qq378 qq523 qq481 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq594 qq595 qq8
                   have qq597 := @RankCircuits.Cash.Proof.both ℝ _ qq369 qq379 qq526 qq525 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq593 qq596 qq8
                   have qq598 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq373 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                   have qq599 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq381 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have qq600 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq383 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have qq601 := @RankCircuits.Cash.Proof.both ℝ _ qq382 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq383) qq506 qq510 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq599 qq600 qq8
                   have qq602 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq601 qq598 qq8
                   have qq603 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq597 qq602 qq8
                   have qq607 := fun (qq1 : ¬Nat.cast l * C s * ((1 + 2 * s.q) * (s.a + s.b)) ≤ (1 + 2 * s.q) * (Nat.cast m * (C s * s.b))) => have qq93 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq92
                     (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq114 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq93 qq94 qq113 :);
                     have qq140 := (RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq31 qq114 qq139 :); have qq160 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq140 qq141 qq159 :);
                     have qq275 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq225 qq114 qq274 :);
                     have qq303 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq275 qq180 qq302 :); have qq322 := (fun (qq6 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge
                     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq4)) => have qq165 := (RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heq _ _ qq163 qq6 qq164) qq34 :); have qq179 := (RankCircuits.Cash.Proof.heqMul _ _ _
                     (RankCircuits.Cash.Proof.heqMul _ _ _ qq165 qq77) qq178 :); have qq189 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq184 qq179 qq188 :);
                     have qq206 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq160 qq189 qq205 :);
                     have qq320 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq206 qq303 qq319 :);
                     have qq321 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq27 qq320 qq89 :); (RankCircuits.Cash.Proof.hfalse qq321 :) :);
                     have qq568 := (RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq353 qq114 qq567 :); have qq605 := (fun (qq323 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.gt
                     (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq4)) => have qq412 := (RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq323 qq411 qq339 :);
                     have qq477 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq412 qq114 qq476 :);
                     have qq592 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq477 qq568 qq591 :);
                     have qq604 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq388 qq592 qq603 :); (RankCircuits.Cash.Proof.hfalse qq604 :) :);
                     (Or.elim (RankCircuits.Cash.Proof.branchWeak _ _ qq5) qq322 qq605 :)
                   exact Classical.byContradiction qq607)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 qqi2
   let qq2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have qq3 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨1, 0, 0⟩) rfl
   have qq4 := @RankCircuits.Cash.Proof.azl ℝ qq2 RankCircuits.Cash.Proof.z
   have qq5 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq4
   let qq6 := RankCircuits.Cash.Proof.pre s.q 1 RankCircuits.Cash.Proof.eps
   have qq7 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq6)
   have qq8 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.q) qq5 qq7
   have qq9 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq8 q
   have qq10 := @RankCircuits.Cash.Proof.normAtom ℝ qq2 (Nat.cast l)
   have qq11 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq4
   have qq12 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast l) 1 RankCircuits.Cash.Proof.eps))
   have qq13 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq10 qq11 qq12
   have qq14 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq13 (@RankCircuits.Cash.Rules.natNonneg ℝ qq2 l)
   have qq15 := @RankCircuits.Cash.Proof.epsL ℝ qq2 (RankCircuits.Cash.Proof.pre (Nat.cast l) 1 RankCircuits.Cash.Proof.eps)
   have qq16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 1 qq15) rfl
   have qq17 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq9 qq14 qq16
   let qq18 := s.q⁻¹
   let qq19 := RankCircuits.Cash.Proof.pre qq18 1 RankCircuits.Cash.Proof.eps
   have qq20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq19) rfl
   have qq21 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq18) qq20
   have qq22 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq2 1 s.q) qq21
   have qq23 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq24 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.a) (RankCircuits.Cash.Proof.normNeg _ _ _ qq22 qq23) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have qq25 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq24 ha
   have qq28 := fun (qq26 : 0 < qq18) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ qq18 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq18) qq11
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) qq26
   have qq30 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq31 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.q) qq30
   let qq32 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq6
   have qq33 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq31 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq32)
   have qq35 := fun (qq29 : s.q ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq33 qq29
   have qq36 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ qq2 s.q)
   have qq38 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq40 := fun (qq37 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge qq32) => have qq39 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq37 qq9 qq38 :); (RankCircuits.Cash.Proof.hfalse qq39 :)
   have qq41 := Or.resolve_right (Or.imp qq28 qq35 (And.left (And.right qq36))) qq40
   have qq42 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq25 qq41 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq19 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _))
   let qq43 := RankCircuits.Cash.Proof.pre s.a 1 RankCircuits.Cash.Proof.eps
   have qq44 := RankCircuits.Cash.Proof.preL (Nat.cast l) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq43)
   have qq45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 1 qq44) rfl
   have qq46 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq17 qq42 qq45
   have qq47 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨61, 0, 1369⟩) rfl
   let qq48 := RankCircuits.Cash.Proof.pre (Nat.cast l) 1 qq43
   let qq49 := RankCircuits.Cash.Proof.pre s.q 1 qq48
   have qq50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨61, 0, 1369⟩) (⟨61, 0, 1369⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq49) (@Eq.refl Bool true)
   have qq51 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq46 qq47 qq50
   have qq54 := fun (qq52 : s.q = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq33 qq52
   have qq56 := RankCircuits.Cash.Proof.preL s.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq19)
   have qq57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq56 rfl
   have qq58 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.q) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq18) qq57
   let qq59 := RankCircuits.Cash.Proof.pre s.q 1 qq19
   have qq60 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq61 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) (RankCircuits.Cash.Proof.normNeg _ _ _ qq58 qq60) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq63 := fun (qq55 : s.q * qq18 = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq61 qq55
   have qq64 := Or.imp qq54 qq63 (And.right (And.right (And.right qq36)))
   have qq67 := fun (qq65 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq qq32) => have qq66 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq65 qq9 qq38 :); (RankCircuits.Cash.Proof.hfalse qq66 :)
   let qq68 := RankCircuits.Cash.Proof.pre (md s) 1 RankCircuits.Cash.Proof.eps
   have qq69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq68) rfl
   have qq70 := RankCircuits.Cash.Proof.preR (md s) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq19)
   have qq71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 1 qq70) (@Eq.refl Bool true)
   have qq72 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq69 qq71 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have qq73 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left qq64 qq67) qq72
   have qq74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 9, 1369⟩) (⟨0, 9, 1369⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq68) rfl
   let qq75 := RankCircuits.Cash.Proof.pre (md s) 1 qq19
   let qq76 := RankCircuits.Cash.Proof.pre s.q 1 qq75
   have qq77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 9, 1369⟩) (⟨9, 0, 1369⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq76) (@Eq.refl Bool true)
   let qq78 := RankCircuits.Cash.Proof.leaf ⟨9, 0, 1369⟩ qq76
   have qq79 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq78 (RankCircuits.Cash.Proof.leaf ⟨0, 9, 1369⟩ qq68)
   have qq80 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq77 qq74 qq79
   have qq81 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq51 (RankCircuits.Cash.Proof.heqMul _ _ _ qq73 qq80) (@RankCircuits.Cash.Proof.right1 ℝ _ qq78 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     (@RankCircuits.Cash.Proof.aj ℝ _ qq78 _))
   have qq82 := @RankCircuits.Cash.Proof.normAtom ℝ qq2 (Nat.cast n)
   have qq83 := @RankCircuits.Cash.Proof.azl ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have qq84 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ qq2) (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq83
   have qq85 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq86 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast 0) RankCircuits.Cash.Proof.eps) _ _ qq84 qq85
   let qq87 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps
   have qq88 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq87) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have qq89 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq82 qq86 qq88
   have qq90 := @RankCircuits.Cash.Proof.sendGap ℝ qq2 ℕ (RankCircuits.Cash.embeddingNat ℝ) 0 n rfl qqi1
   have qq91 := RankCircuits.Cash.Proof.certify _ _ _ _ qq89 qq90
   have qq92 := RankCircuits.Cash.Proof.preR s.a _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq87)
   have qq93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq92 rfl
   have qq94 := RankCircuits.Cash.Proof.preR qq18 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq87)
   have qq95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq94 rfl
   let qq96 := RankCircuits.Cash.Proof.pre qq18 1 qq87
   let qq97 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq96
   let qq98 := RankCircuits.Cash.Proof.pre s.a 1 qq87
   let qq99 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq98
   have qq100 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq95 qq93 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq97 qq99)
   have qq101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq19) rfl
   have qq102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq43) rfl
   have qq103 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq101 qq102 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq104 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq19) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq43)) (RankCircuits.Cash.Proof.node qq97 qq99)
   have qq105 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq103 qq100 qq104
   have qq106 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq91 qq25 qq105
   have qq107 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨1, 0, 9⟩) rfl
   have qq108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq96) (@Eq.refl Bool true)
   have qq109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq98) rfl
   let qq110 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 9⟩ qq96
   let qq111 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 9⟩ qq98
   have qq112 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq108 qq109 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq110 qq111)
   have qq113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq19) rfl
   have qq114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq43) rfl
   have qq115 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq113 qq114 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let qq116 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 9⟩ qq19
   let qq117 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 9⟩ qq43
   have qq118 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq110 qq111) (RankCircuits.Cash.Proof.node qq116 qq117)
   have qq119 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq112 qq115 qq118
   have qq120 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq106 qq107 qq119
   have qq121 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have qq122 := @RankCircuits.Cash.Proof.epsL ℝ qq2 RankCircuits.Cash.Proof.eps
   have qq123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) qq122 rfl
   have qq124 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq2 10) qq123
   have qq125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) qq122 rfl
   have qq126 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq124 qq125
   have qq127 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq2 1 10) qq126
   have qq128 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 9⟩ RankCircuits.Cash.Proof.eps) qq32
   have qq129 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq127 qq31 qq128
   have qq130 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq129 ql
   have qq131 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨10, 0, 0⟩) rfl
   have qq132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) qq122 rfl
   have qq133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq6) rfl
   have qq134 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq6)
   have qq135 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq132 qq133 qq134
   have qq136 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq130 qq131 qq135
   have qq137 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq6)
   have qq138 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.q) qq137
   have qq139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq43) rfl
   have qq140 := RankCircuits.Cash.Proof.preL s.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq43)
   have qq141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq140 rfl
   have qq142 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq139 qq141 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have qq143 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq138 (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.a) qq142
   have qq144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR s.q _ _ _ 1 qq44) rfl
   have qq145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq44 rfl
   let qq146 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq49
   let qq147 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq48
   have qq148 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq144 qq145 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq146 qq147)
   have qq149 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq10 qq143 qq148
   have qq150 := RankCircuits.Cash.Proof.preL s.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq48)
   have qq151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq150 rfl
   have qq152 := RankCircuits.Cash.Proof.preB s.q _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq48)
   have qq153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq152 rfl
   let qq154 := RankCircuits.Cash.Proof.pre s.q 2 qq48
   let qq155 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq154
   have qq156 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq153 qq151 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq155 qq146)
   have qq157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq49) (@Eq.refl Bool true)
   have qq158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq48) rfl
   have qq159 := @RankCircuits.Cash.Proof.mulR ℝ _ qq146 qq147 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq146 qq147 (RankCircuits.Cash.Proof.node qq146 qq147) qq157 qq158
     (@RankCircuits.Cash.Proof.aj ℝ qq2 qq146 qq147)
   have qq160 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq49 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq161 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq49) (RankCircuits.Cash.Proof.node qq155 qq147)
   have qq162 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq160 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq147 qq155) qq161
   have qq163 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq159 qq156 qq162
   have qq164 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.q)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) qq149 qq163
   have qq165 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq32
   have qq166 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq31 qq165
   have qq167 := RankCircuits.Cash.Proof.preL s.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq68)
   have qq168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq167 rfl
   have qq169 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq69 qq168 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq170 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq166 (@RankCircuits.Cash.Proof.normAtom ℝ qq2 (md s)) qq169
   have qq171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq6) rfl
   have qq172 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq2 8) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.q) qq171
   have qq173 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 1 qq15) rfl
   have qq174 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq172 qq10 qq173
   have qq175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 1 qq44) rfl
   have qq176 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
   let qq177 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ qq49
   have qq178 := @RankCircuits.Cash.Proof.normMul ℝ _ (8 * s.q * Nat.cast l) s.a (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ (RankCircuits.Cash.Proof.pre s.q 1 (RankCircuits.Cash.Proof.pre (Nat.cast l) 1 RankCircuits.Cash.Proof.eps)))
     (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq43) qq177 qq174 (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.a) qq175
   have qq179 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq170 qq178 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ qq177 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ qq177) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let qq180 := RankCircuits.Cash.Proof.pre s.q 1 qq68
   have qq181 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq180 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq182 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq49 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have qq183 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq184 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq68
   let qq185 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq68
   have qq186 := @RankCircuits.Cash.Proof.both ℝ _ qq177 qq184 (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ qq49) qq185 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq182 qq183 qq4
   have qq187 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq186 qq181 qq4
   have qq188 := RankCircuits.Cash.Proof.normNeg _ _ _ qq179 qq187
   have qq189 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq49 (⟨2, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 6, 0⟩) rfl
   let qq190 := RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ qq49
   have qq191 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq189 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq190 qq185)
   let qq192 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq180
   let qq193 := RankCircuits.Cash.Proof.node qq155 qq192
   have qq194 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq155 qq192) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq193 qq147)
   have qq195 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq190 qq185) (RankCircuits.Cash.Proof.node qq193 qq147)
   have qq196 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq191 qq194 qq195
   have qq197 := RankCircuits.Cash.Proof.normSub ((1 + s.q) * (Nat.cast l * C s)) _ _ _ _ qq164 qq188 qq196
   have qq199 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨1, 0, 5⟩) rfl
   have qq200 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 5⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq48) rfl
   have qq201 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 5⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq154) (@Eq.refl Bool true)
   have qq202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 5⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq180) rfl
   let qq203 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ qq154
   let qq204 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ qq180
   have qq205 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq201 qq202 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq203 qq204)
   let qq206 := RankCircuits.Cash.Proof.node qq203 qq204
   let qq207 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ qq48
   have qq208 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq205 qq200 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq206 qq207)
   have qq209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨1, 0, 5⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq49) rfl
   have qq210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq68) rfl
   let qq211 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq49
   let qq212 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ qq68
   have qq213 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq209 qq210 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq211 qq212)
   let qq214 := RankCircuits.Cash.Proof.node qq211 qq212
   let qq215 := RankCircuits.Cash.Proof.node qq206 qq207
   have qq216 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq213 qq208 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq214 qq215)
   have qq218 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq49) rfl
   have qq219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 5⟩) (⟨0, 1, 5⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq68) rfl
   have qq220 := @RankCircuits.Cash.Proof.mulR ℝ _ qq211 qq212 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq211 qq212 qq214 qq218 qq219 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq211 qq212)
   have qq221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 5⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq154) (@Eq.refl Bool true)
   have qq222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 5⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq180) rfl
   have qq223 := @RankCircuits.Cash.Proof.mulR ℝ _ qq203 qq204 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq203 qq204 qq206 qq221 qq222 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq203 qq204)
   have qq224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 5⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq48) rfl
   have qq225 := @RankCircuits.Cash.Proof.mulR ℝ _ qq206 qq207 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq206 qq207 qq215 qq223 qq224 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq206 qq207)
   have qq226 := @RankCircuits.Cash.Proof.mulR ℝ _ qq214 qq215 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq214 qq215 (RankCircuits.Cash.Proof.node qq214 qq215) qq220 qq225
     (@RankCircuits.Cash.Proof.aj ℝ qq2 qq214 qq215)
   have qq227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 5⟩) (⟨0, 5, 2⟩) qq150 rfl
   have qq228 := RankCircuits.Cash.Proof.preB s.q _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq68)
   have qq229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 5⟩) (⟨0, 5, 2⟩) qq228 rfl
   have qq230 := RankCircuits.Cash.Proof.preB s.q _ _ _ 1 2 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq48)
   have qq231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 5⟩) (⟨0, 5, 2⟩) qq230 rfl
   let qq232 := RankCircuits.Cash.Proof.pre s.q 3 qq48
   let qq233 := RankCircuits.Cash.Proof.leaf ⟨0, 5, 2⟩ qq232
   let qq234 := RankCircuits.Cash.Proof.pre s.q 2 qq68
   let qq235 := RankCircuits.Cash.Proof.leaf ⟨0, 5, 2⟩ qq234
   have qq236 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq231 qq229 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq233 qq235)
   let qq237 := RankCircuits.Cash.Proof.node qq233 qq235
   let qq238 := RankCircuits.Cash.Proof.leaf ⟨0, 5, 2⟩ qq49
   have qq239 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq236 qq227 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq237 qq238)
   have qq240 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) qq152 rfl
   have qq241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨0, 1, 5⟩) (⟨5, 0, 2⟩) qq167 rfl
   let qq242 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ qq154
   let qq243 := RankCircuits.Cash.Proof.leaf ⟨5, 0, 2⟩ qq180
   have qq244 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq240 qq241 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq242 qq243)
   have qq245 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.node qq242 qq243) (RankCircuits.Cash.Proof.node qq237 qq238)
   have qq246 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq244 qq239 qq245
   have qq247 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq49 (⟨0, 1, 0⟩) (⟨0, 5, 2⟩) (⟨0, 8, 2⟩) rfl
   let qq248 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 2⟩ qq49
   have qq249 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq247 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq248 qq212)
   let qq250 := RankCircuits.Cash.Proof.node qq248 qq212
   have qq251 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq249 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq237 qq250)
   have qq252 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq154 (⟨1, 0, 5⟩) (⟨10, 0, 0⟩) (⟨61, 0, 5⟩) rfl
   have qq253 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq180 (⟨1, 0, 5⟩) (⟨5, 0, 2⟩) (⟨11, 0, 5⟩) rfl
   let qq254 := RankCircuits.Cash.Proof.leaf ⟨61, 0, 5⟩ qq154
   let qq255 := RankCircuits.Cash.Proof.leaf ⟨11, 0, 5⟩ qq180
   have qq256 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq252 qq253 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq254 qq255)
   let qq257 := RankCircuits.Cash.Proof.node qq254 qq255
   have qq258 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq256 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq257 qq207)
   have qq259 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq237 qq250) (RankCircuits.Cash.Proof.node qq257 qq207)
   have qq260 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq251 qq258 qq259
   have qq261 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq226 qq246 qq260
   have qq263 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨33, 0, 684⟩) rfl
   have qq264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 5, 2⟩) (⟨33, 0, 684⟩) (⟨0, 11, 136⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq232) (@Eq.refl Bool true)
   have qq265 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 5, 2⟩) (⟨33, 0, 684⟩) (⟨0, 11, 136⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq234) rfl
   let qq266 := RankCircuits.Cash.Proof.leaf ⟨0, 11, 136⟩ qq232
   let qq267 := RankCircuits.Cash.Proof.leaf ⟨0, 11, 136⟩ qq234
   have qq268 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq264 qq265 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq266 qq267)
   have qq269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 8, 2⟩) (⟨33, 0, 684⟩) (⟨0, 88, 684⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq49) rfl
   have qq270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨33, 0, 684⟩) (⟨0, 11, 1369⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq68) rfl
   let qq271 := RankCircuits.Cash.Proof.leaf ⟨0, 88, 684⟩ qq49
   have qq272 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq271 (RankCircuits.Cash.Proof.leaf ⟨0, 11, 1369⟩ qq68)
   have qq273 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq269 qq270 qq272
   let qq274 := RankCircuits.Cash.Proof.node qq266 qq267
   let qq275 := RankCircuits.Cash.Proof.node qq271 (RankCircuits.Cash.Proof.leaf ⟨0, 11, 1369⟩ qq68)
   have qq276 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq268 qq273 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq274 qq275)
   have qq277 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨33, 0, 684⟩) (⟨11, 0, 1369⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq48) rfl
   have qq278 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨61, 0, 5⟩) (⟨33, 0, 684⟩) (⟨671, 0, 1369⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq154) rfl
   have qq279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 5⟩) (⟨33, 0, 684⟩) (⟨121, 0, 1369⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq180) rfl
   let qq280 := RankCircuits.Cash.Proof.leaf ⟨671, 0, 1369⟩ qq154
   let qq281 := RankCircuits.Cash.Proof.leaf ⟨121, 0, 1369⟩ qq180
   have qq282 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq278 qq279 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq280 qq281)
   let qq283 := RankCircuits.Cash.Proof.node qq280 qq281
   let qq284 := RankCircuits.Cash.Proof.leaf ⟨11, 0, 1369⟩ qq48
   have qq285 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq282 qq277 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq283 qq284)
   have qq286 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq274 qq275) (RankCircuits.Cash.Proof.node qq283 qq284)
   have qq287 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq276 qq285 qq286
   let qq289 := RankCircuits.Cash.Proof.node qq110 qq266
   let qq290 := RankCircuits.Cash.Proof.node qq267 qq111
   have qq291 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq110 qq266) (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq111 qq267) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq289 qq290)
   let qq292 := RankCircuits.Cash.Proof.node qq289 qq290
   have qq293 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq291 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq292 qq275)
   let qq294 := RankCircuits.Cash.Proof.node qq284 qq116
   have qq295 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq116 qq284) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq294 qq117)
   let qq296 := RankCircuits.Cash.Proof.node qq294 qq117
   have qq297 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq295 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq283 qq296)
   let qq298 := RankCircuits.Cash.Proof.node qq283 qq296
   have qq299 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq292 qq275) qq298
   have qq300 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq293 qq297 qq299
   let qq302 := RankCircuits.Cash.Proof.node qq78 qq289
   have qq303 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq78 qq289) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq302 qq290)
   have qq304 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq49 (⟨61, 0, 1369⟩) (⟨0, 88, 684⟩) (⟨0, 23, 273⟩) rfl
   have qq305 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq68 (⟨0, 9, 1369⟩) (⟨0, 11, 1369⟩) (⟨0, 2, 136⟩) rfl
   let qq306 := RankCircuits.Cash.Proof.leaf ⟨0, 23, 273⟩ qq49
   let qq307 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 136⟩ qq68
   have qq308 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq304 qq305 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq306 qq307)
   let qq309 := RankCircuits.Cash.Proof.node qq302 qq290
   let qq310 := RankCircuits.Cash.Proof.node qq306 qq307
   have qq311 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq303 qq308 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq309 qq310)
   have qq312 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq309 qq310) qq298
   have qq313 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq311 qq312
   have qq315 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ qq143 qq5 (@RankCircuits.Cash.Proof.azr ℝ _ _)) cp
   have qq316 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq14 qq315 qq148
   have qq317 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨11, 0, 0⟩) rfl
   have qq318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨11, 0, 0⟩) (⟨11, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq6) rfl
   have qq319 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq9 qq317 qq318
   have qq320 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq6 (⟨0, 10, 0⟩) (⟨11, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq321 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq320 qq137
   have qq322 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq136 qq319 qq321
   have qq323 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq322 qq316 qq163
   have qq324 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨1, 0, 1⟩) rfl
   have qq325 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq49) rfl
   have qq326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq154) rfl
   have qq327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq48) rfl
   let qq328 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq154
   let qq329 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ qq48
   have qq330 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq326 qq327 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq328 qq329)
   let qq331 := RankCircuits.Cash.Proof.node qq328 qq329
   have qq332 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq325 qq330 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq146 qq331)
   have qq333 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq323 qq324 qq332
   have qq334 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq154) rfl
   have qq335 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq48) rfl
   have qq336 := @RankCircuits.Cash.Proof.mulR ℝ _ qq328 qq329 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq328 qq329 qq331 qq334 qq335 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq328 qq329)
   have qq337 := @RankCircuits.Cash.Proof.mulR ℝ _ qq146 qq331 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq146 qq331 (RankCircuits.Cash.Proof.node qq146 qq331) qq157 qq336
     (@RankCircuits.Cash.Proof.aj ℝ qq2 qq146 qq331)
   have qq338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) qq152 rfl
   have qq339 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 1⟩) (⟨0, 5, 0⟩) qq230 rfl
   have qq340 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 1⟩) (⟨0, 5, 0⟩) qq150 rfl
   let qq341 := RankCircuits.Cash.Proof.leaf ⟨0, 5, 0⟩ qq232
   let qq342 := RankCircuits.Cash.Proof.leaf ⟨0, 5, 0⟩ qq49
   have qq343 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq339 qq340 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq341 qq342)
   have qq344 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq154) (RankCircuits.Cash.Proof.node qq341 qq342)
   have qq345 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq338 qq343 qq344
   have qq346 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq49 (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) (⟨0, 4, 0⟩) rfl
   let qq347 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ qq49
   have qq348 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq346 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq341 qq347)
   have qq349 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq154 (⟨1, 0, 1⟩) (⟨0, 10, 0⟩) (⟨0, 19, 1⟩) rfl
   let qq350 := RankCircuits.Cash.Proof.leaf ⟨0, 19, 1⟩ qq154
   have qq351 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq349 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq350 qq329)
   have qq352 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq341 qq347) (RankCircuits.Cash.Proof.node qq350 qq329)
   have qq353 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq348 qq351 qq352
   have qq354 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq337 qq345 qq353
   have qq355 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq136 qq333 qq354
   have qq356 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨2, 0, 684⟩) rfl
   have qq357 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 5, 0⟩) (⟨2, 0, 684⟩) (⟨0, 2, 136⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq232) rfl
   have qq358 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨2, 0, 684⟩) (⟨0, 8, 684⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq49) rfl
   let qq359 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 136⟩ qq232
   let qq360 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 684⟩ qq49
   have qq361 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq357 qq358 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq359 qq360)
   have qq362 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 19, 1⟩) (⟨2, 0, 684⟩) (⟨0, 19, 684⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq154) rfl
   have qq363 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 684⟩) (⟨1, 0, 684⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq48) rfl
   let qq364 := RankCircuits.Cash.Proof.leaf ⟨0, 19, 684⟩ qq154
   let qq365 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 684⟩ qq48
   have qq366 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq362 qq363 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq364 qq365)
   let qq367 := RankCircuits.Cash.Proof.node qq359 qq360
   have qq368 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq367 (RankCircuits.Cash.Proof.node qq364 qq365)
   have qq369 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq361 qq366 qq368
   have qq370 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq355 qq356 qq369
   let qq371 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 9⟩ qq19
   let qq372 := RankCircuits.Cash.Proof.node qq365 qq371
   let qq373 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 9⟩ qq43
   have qq374 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq365 qq371) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq372 qq373)
   let qq375 := RankCircuits.Cash.Proof.node qq372 qq373
   have qq376 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq374 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq364 qq375)
   have qq377 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq367 (RankCircuits.Cash.Proof.node qq364 qq375)
   have qq378 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq376 qq377
   have qq379 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq19) rfl
   have qq380 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq43) rfl
   have qq381 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq379 qq380 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq371 qq373)
   have qq382 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq25 qq107 qq381
   have qq383 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq370 qq382 qq378
   have qq384 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq232 (⟨0, 11, 136⟩) (⟨0, 2, 136⟩) (⟨0, 13, 136⟩) rfl
   let qq385 := RankCircuits.Cash.Proof.leaf ⟨0, 13, 136⟩ qq232
   have qq386 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq384 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq110 qq385)
   let qq387 := RankCircuits.Cash.Proof.node qq110 qq385
   have qq388 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq386 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq78 qq387)
   let qq389 := RankCircuits.Cash.Proof.node qq78 qq387
   have qq390 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq388 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq389 qq290)
   have qq391 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq49 (⟨0, 23, 273⟩) (⟨0, 8, 684⟩) (⟨0, 131, 1369⟩) rfl
   let qq392 := RankCircuits.Cash.Proof.leaf ⟨0, 131, 1369⟩ qq49
   have qq393 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq391 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq392 qq307)
   have qq394 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq389 qq290) (RankCircuits.Cash.Proof.node qq392 qq307)
   have qq395 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq390 qq393 qq394
   have qq396 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq154 (⟨671, 0, 1369⟩) (⟨0, 19, 684⟩) (⟨633, 0, 1369⟩) rfl
   let qq397 := RankCircuits.Cash.Proof.leaf ⟨633, 0, 1369⟩ qq154
   have qq398 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq396 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq397 qq281)
   have qq399 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq43 (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
   have qq400 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq48 (⟨11, 0, 1369⟩) (⟨1, 0, 684⟩) (⟨13, 0, 1369⟩) rfl
   have qq401 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq19 (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) rfl
   have qq402 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq400 qq401 (@RankCircuits.Cash.Proof.azr ℝ _ _)
   let qq403 := RankCircuits.Cash.Proof.leaf ⟨13, 0, 1369⟩ qq48
   have qq404 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq402 qq399 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq403)
   have qq405 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq397 qq281) qq403
   have qq406 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq398 qq404 qq405
   have qq407 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq395 qq406 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq409 := RankCircuits.Cash.Proof.preR s.a _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq19)
   have qq410 := RankCircuits.Cash.Proof.preR (Nat.cast l) _ _ _ 1 qq409
   have qq411 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 1 qq410) (@Eq.refl Bool true)
   have qq412 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq157 qq411 (@RankCircuits.Cash.Proof.ajs ℝ _ qq146 _)
   have qq413 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left qq64 qq67) qq412
   have qq414 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 684⟩) (⟨2, 0, 684⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq49) rfl
   let qq415 := RankCircuits.Cash.Proof.pre (Nat.cast l) 1 (RankCircuits.Cash.Proof.pre s.a 1 qq19)
   let qq416 := RankCircuits.Cash.Proof.pre s.q 2 qq415
   have qq417 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 684⟩) (⟨0, 2, 684⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq416) (@Eq.refl Bool true)
   let qq418 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 684⟩ qq416
   have qq419 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq418 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 684⟩ qq49)
   have qq420 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq417 qq414 qq419
   have qq421 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq122 rfl
   have qq422 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq59) (@Eq.refl Bool true)
   let qq423 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq59
   have qq424 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq423
   have qq425 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq421 qq422 qq424
   have qq426 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left qq64 qq67) qq425
   have qq427 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ qq413 qq420) qq426 (@RankCircuits.Cash.Proof.both ℝ _ qq418 _ _ qq423 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ qq418 _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ qq423) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have qq428 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq180) rfl
   have qq429 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 1 qq70) (@Eq.refl Bool true)
   let qq430 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq180
   let qq431 := RankCircuits.Cash.Proof.pre s.q 2 qq75
   let qq432 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq431
   have qq433 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq428 qq429 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq430 qq432)
   have qq434 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq76) qq184) (RankCircuits.Cash.Proof.node qq430 qq432)
   have qq435 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq72 qq433 qq434
   have qq436 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left qq64 qq67) qq435
   have qq437 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨7, 0, 1369⟩) (⟨0, 7, 1369⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq76) rfl
   have qq438 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7, 0, 1369⟩) (⟨7, 0, 1369⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq68) rfl
   let qq439 := RankCircuits.Cash.Proof.leaf ⟨0, 7, 1369⟩ qq76
   let qq440 := RankCircuits.Cash.Proof.leaf ⟨7, 0, 1369⟩ qq68
   have qq441 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq437 qq438 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq439 qq440)
   have qq442 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨7, 0, 1369⟩) (⟨0, 7, 1369⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq180) rfl
   have qq443 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7, 0, 1369⟩) (⟨7, 0, 1369⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq431) (@Eq.refl Bool true)
   let qq444 := RankCircuits.Cash.Proof.leaf ⟨0, 7, 1369⟩ qq180
   let qq445 := RankCircuits.Cash.Proof.leaf ⟨7, 0, 1369⟩ qq431
   have qq446 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq442 qq443 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq444 qq445)
   have qq447 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq439 qq440) (RankCircuits.Cash.Proof.node qq444 qq445)
   have qq448 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq441 qq446 qq447
   have qq449 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq6) rfl
   have qq450 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq2 2) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.q) qq449
   have qq451 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq6)
   have qq452 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq450 qq451
   have qq453 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq167 rfl
   have qq454 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq69 qq453 (@RankCircuits.Cash.Proof.aj ℝ _ qq184 _)
   have qq455 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq452 (@RankCircuits.Cash.Proof.normAtom ℝ qq2 (md s)) qq454
   have qq456 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq457 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq458 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq48
   have qq459 := @RankCircuits.Cash.Proof.both ℝ _ qq146 qq147 qq211 qq458 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq456 qq457 qq4
   have qq460 := RankCircuits.Cash.Proof.normNeg _ _ _ qq149 qq459
   let qq461 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq180
   have qq462 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq211 qq184) (RankCircuits.Cash.Proof.node qq461 qq458)
   have qq463 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq184 qq211) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq461 qq458) qq462
   have qq464 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq455 qq460 qq463
   have qq465 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq464 h
   have qq466 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨17, 0, 2739⟩) rfl
   have qq467 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨17, 0, 2739⟩) (⟨0, 17, 2739⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq49) rfl
   have qq468 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17, 0, 2739⟩) (⟨17, 0, 2739⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq68) rfl
   let qq469 := RankCircuits.Cash.Proof.leaf ⟨0, 17, 2739⟩ qq49
   let qq470 := RankCircuits.Cash.Proof.leaf ⟨17, 0, 2739⟩ qq68
   have qq471 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq467 qq468 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq469 qq470)
   have qq472 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨17, 0, 2739⟩) (⟨17, 0, 1369⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq180) rfl
   have qq473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨17, 0, 2739⟩) (⟨0, 17, 2739⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq48) rfl
   have qq474 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq472 qq473 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let qq475 := RankCircuits.Cash.Proof.leaf ⟨0, 17, 2739⟩ qq48
   have qq476 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq469 qq470) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨17, 0, 1369⟩ qq180) qq475)
   have qq477 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq471 qq474 qq476
   have qq478 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq465 qq466 qq477
   have qq479 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq68 (⟨7, 0, 1369⟩) (⟨17, 0, 2739⟩) (⟨31, 0, 2739⟩) rfl
   let qq480 := RankCircuits.Cash.Proof.leaf ⟨31, 0, 2739⟩ qq68
   let qq481 := RankCircuits.Cash.Proof.node qq469 qq480
   have qq482 := @RankCircuits.Cash.Proof.right1 ℝ _ qq469 qq470 qq440 qq480 qq481 qq479 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq469 qq480)
   have qq483 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq482 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq439 qq481)
   have qq484 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq180 (⟨0, 7, 1369⟩) (⟨17, 0, 1369⟩) (⟨1, 0, 136⟩) rfl
   let qq485 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 136⟩ qq180
   let qq486 := RankCircuits.Cash.Proof.node qq475 qq445
   have qq487 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq484 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq445 qq475) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq485 qq486)
   let qq488 := RankCircuits.Cash.Proof.node qq485 qq486
   have qq489 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq439 qq481) qq488
   have qq490 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq483 qq487 qq489
   have qq491 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ qq436 qq448) qq478 qq490
   have qq492 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq439
   let qq493 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq439
   have qq494 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq492 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq493 qq418)
   have qq495 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq49 (⟨2, 0, 684⟩) (⟨0, 17, 2739⟩) (⟨0, 9, 2739⟩) rfl
   let qq496 := RankCircuits.Cash.Proof.leaf ⟨0, 9, 2739⟩ qq49
   have qq497 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq495 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq496 qq423)
   let qq498 := RankCircuits.Cash.Proof.node qq496 qq423
   have qq499 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq497 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq498 qq480)
   let qq500 := RankCircuits.Cash.Proof.node qq493 qq418
   let qq501 := RankCircuits.Cash.Proof.node qq498 qq480
   have qq502 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq494 qq499 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq500 qq501)
   have qq503 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq500 qq501) qq488
   have qq504 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq502 qq503
   have qq505 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ qq427 qq491 qq504
   have qq506 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq76 (⟨9, 0, 1369⟩) (⟨0, 7, 1369⟩) (⟨1, 0, 684⟩) rfl
   let qq507 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 684⟩ qq76
   have qq508 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq507
   have qq509 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq506 qq508
   let qq510 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq507
   have qq511 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq509 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq510 qq387)
   let qq512 := RankCircuits.Cash.Proof.node qq267 qq418
   have qq513 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq267 qq418) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq512 qq111)
   let qq514 := RankCircuits.Cash.Proof.node qq510 qq387
   let qq515 := RankCircuits.Cash.Proof.node qq512 qq111
   have qq516 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq511 qq513 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq514 qq515)
   have qq517 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq68 (⟨0, 2, 136⟩) (⟨31, 0, 2739⟩) (⟨0, 9, 2739⟩) rfl
   have qq518 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq49 (⟨0, 131, 1369⟩) (⟨0, 9, 2739⟩) (⟨0, 271, 2739⟩) rfl
   let qq519 := RankCircuits.Cash.Proof.leaf ⟨0, 271, 2739⟩ qq49
   have qq520 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq518 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq519 qq423)
   let qq521 := RankCircuits.Cash.Proof.node qq519 qq423
   let qq522 := RankCircuits.Cash.Proof.leaf ⟨0, 9, 2739⟩ qq68
   have qq523 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq520 qq517 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq521 qq522)
   let qq524 := RankCircuits.Cash.Proof.node qq514 qq515
   let qq525 := RankCircuits.Cash.Proof.node qq521 qq522
   have qq526 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq516 qq523 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq524 qq525)
   have qq527 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq180 (⟨121, 0, 1369⟩) (⟨1, 0, 136⟩) (⟨131, 0, 1369⟩) rfl
   let qq528 := RankCircuits.Cash.Proof.leaf ⟨131, 0, 1369⟩ qq180
   have qq529 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq527 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq397 qq528)
   have qq530 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq48 (⟨13, 0, 1369⟩) (⟨0, 17, 2739⟩) (⟨9, 0, 2739⟩) rfl
   let qq531 := RankCircuits.Cash.Proof.leaf ⟨9, 0, 2739⟩ qq48
   have qq532 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq530 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq531 qq445)
   let qq533 := RankCircuits.Cash.Proof.node qq397 qq528
   let qq534 := RankCircuits.Cash.Proof.node qq531 qq445
   have qq535 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq529 qq532 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq533 qq534)
   have qq536 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq524 qq525) (RankCircuits.Cash.Proof.node qq533 qq534)
   have qq537 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq526 qq535 qq536
   have qq539 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq19) rfl
   have qq540 := RankCircuits.Cash.Proof.preL qq18 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq87)
   have qq541 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq540 rfl
   have qq542 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq19) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq96)
   have qq543 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq539 qq541 qq542
   have qq544 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq41 qq91 qq543
   have qq545 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq96) rfl
   let qq546 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 9⟩ qq96
   have qq547 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq545 qq379 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq546 qq371)
   have qq548 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq544 qq107 qq547
   have qq549 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 5⟩) qq410 rfl
   have qq550 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 5⟩) (RankCircuits.Cash.Proof.preR s.q _ _ _ 2 qq410) (@Eq.refl Bool true)
   have qq551 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 5⟩) (RankCircuits.Cash.Proof.preR s.q _ _ _ 1 qq70) (@Eq.refl Bool true)
   let qq552 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ qq416
   let qq553 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ qq76
   have qq554 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq550 qq551 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq552 qq553)
   let qq555 := RankCircuits.Cash.Proof.node qq553 qq552
   let qq556 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ qq415
   have qq557 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq554 qq549 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq555 qq556)
   have qq558 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 5⟩) (⟨0, 1, 5⟩) qq70 rfl
   have qq559 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR s.q _ _ _ 1 qq410) (@Eq.refl Bool true)
   let qq560 := RankCircuits.Cash.Proof.pre s.q 1 qq415
   let qq561 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq560
   let qq562 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ qq75
   have qq563 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq559 qq558 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq561 qq562)
   have qq564 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.node qq562 qq561) (RankCircuits.Cash.Proof.node qq555 qq556)
   have qq565 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq563 qq557 qq564
   have qq567 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨3, 0, 1369⟩) rfl
   have qq568 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨3, 0, 1369⟩) (⟨1, 0, 2739⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq415) (@Eq.refl Bool true)
   have qq569 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨3, 0, 1369⟩) (⟨1, 0, 2739⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq76) rfl
   have qq570 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨3, 0, 1369⟩) (⟨1, 0, 2739⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq416) rfl
   let qq571 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 2739⟩ qq76
   let qq572 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 2739⟩ qq416
   have qq573 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq569 qq570 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq571 qq572)
   let qq574 := RankCircuits.Cash.Proof.node qq571 qq572
   let qq575 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 2739⟩ qq415
   have qq576 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq573 qq568 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq574 qq575)
   have qq577 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨3, 0, 1369⟩) (⟨0, 1, 2739⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq75) (@Eq.refl Bool true)
   have qq578 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 1369⟩) (⟨0, 3, 1369⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq560) (@Eq.refl Bool true)
   let qq579 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 2739⟩ qq75
   let qq580 := RankCircuits.Cash.Proof.leaf ⟨0, 3, 1369⟩ qq560
   have qq581 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq577 qq578 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq579 qq580)
   have qq582 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq574 qq575) (RankCircuits.Cash.Proof.node qq579 qq580)
   have qq583 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq576 qq581 qq582
   have qq585 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq152 rfl
   have qq586 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 5⟩) (⟨0, 1, 5⟩) qq167 rfl
   let qq587 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq154
   let qq588 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ qq180
   have qq589 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq585 qq586 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq587 qq588)
   have qq590 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 5⟩) qq150 rfl
   have qq591 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 5⟩) qq230 rfl
   have qq592 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 5⟩) (⟨1, 0, 5⟩) qq228 rfl
   let qq593 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ qq232
   let qq594 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ qq234
   have qq595 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq591 qq592 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq593 qq594)
   let qq596 := RankCircuits.Cash.Proof.node qq593 qq594
   let qq597 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ qq49
   have qq598 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq595 qq590 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq596 qq597)
   have qq599 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.node qq587 qq588) (RankCircuits.Cash.Proof.node qq596 qq597)
   have qq600 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq589 qq598 qq599
   have qq602 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨78, 0, 136⟩) rfl
   have qq603 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨78, 0, 136⟩) (⟨13, 0, 136⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq49) rfl
   have qq604 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨78, 0, 136⟩) (⟨13, 0, 136⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq232) rfl
   have qq605 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨78, 0, 136⟩) (⟨13, 0, 136⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq234) rfl
   let qq606 := RankCircuits.Cash.Proof.leaf ⟨13, 0, 136⟩ qq232
   let qq607 := RankCircuits.Cash.Proof.leaf ⟨13, 0, 136⟩ qq234
   have qq608 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq604 qq605 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq606 qq607)
   let qq609 := RankCircuits.Cash.Proof.node qq606 qq607
   let qq610 := RankCircuits.Cash.Proof.leaf ⟨13, 0, 136⟩ qq49
   have qq611 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq608 qq603 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq609 qq610)
   have qq612 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨78, 0, 136⟩) (⟨0, 78, 136⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq154) rfl
   have qq613 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨78, 0, 136⟩) (⟨0, 13, 136⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq180) rfl
   let qq614 := RankCircuits.Cash.Proof.leaf ⟨0, 78, 136⟩ qq154
   let qq615 := RankCircuits.Cash.Proof.leaf ⟨0, 13, 136⟩ qq180
   have qq616 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq612 qq613 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq614 qq615)
   have qq617 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq609 qq610) (RankCircuits.Cash.Proof.node qq614 qq615)
   have qq618 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq611 qq616 qq617
   let qq620 := RankCircuits.Cash.Proof.node qq571 qq606
   let qq621 := RankCircuits.Cash.Proof.node qq607 qq572
   have qq622 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq571 qq606) (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq572 qq607) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq620 qq621)
   let qq623 := RankCircuits.Cash.Proof.node qq620 qq621
   let qq624 := RankCircuits.Cash.Proof.node qq610 qq575
   have qq625 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq622 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq575 qq610) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq623 qq624)
   let qq626 := RankCircuits.Cash.Proof.node qq614 qq579
   let qq627 := RankCircuits.Cash.Proof.node qq615 qq580
   have qq628 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq579 qq614) (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq580 qq615) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq626 qq627)
   let qq629 := RankCircuits.Cash.Proof.node qq626 qq627
   have qq630 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq623 qq624) qq629
   have qq631 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq625 qq628 qq630
   let qq633 := RankCircuits.Cash.Proof.node qq546 qq606
   have qq634 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq546 qq606) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq571 qq633)
   let qq635 := RankCircuits.Cash.Proof.node qq571 qq633
   have qq636 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq634 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq635 qq621)
   let qq637 := RankCircuits.Cash.Proof.node qq635 qq621
   have qq638 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq636 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq637 qq624)
   have qq639 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq637 qq624) (RankCircuits.Cash.Proof.node qq629 qq371)
   have qq640 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq638 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq371 qq629) qq639
   have qq642 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq49 (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨9, 0, 0⟩) rfl
   let qq643 := RankCircuits.Cash.Proof.leaf ⟨9, 0, 0⟩ qq49
   have qq644 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq642 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq643 qq184)
   let qq645 := RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ qq234
   let qq646 := RankCircuits.Cash.Proof.node qq643 qq184
   have qq647 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq644 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq645 qq646)
   have qq648 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq180 (⟨2, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 8, 0⟩) rfl
   let qq649 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ qq180
   have qq650 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq648 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq242 qq649)
   let qq651 := RankCircuits.Cash.Proof.node qq242 qq649
   have qq652 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq650 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq651 qq458)
   have qq653 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq645 qq646) (RankCircuits.Cash.Proof.node qq651 qq458)
   have qq654 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq647 qq652 qq653
   have qq655 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq218 qq69 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq211 qq184)
   have qq656 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq180) rfl
   have qq657 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq48) rfl
   have qq658 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq656 qq657 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq461 qq458)
   have qq659 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq655 qq658 qq462
   have qq660 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) qq167 rfl
   have qq661 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq240 qq660 (@RankCircuits.Cash.Proof.aj ℝ _ qq242 _)
   have qq662 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨2, 0, 0⟩) (⟨0, 20, 0⟩) qq228 rfl
   have qq663 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) qq150 rfl
   let qq664 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ qq49
   have qq665 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq662 qq663 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq645 qq664)
   have qq666 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.node qq242 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq180)) (RankCircuits.Cash.Proof.node qq645 qq664)
   have qq667 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq661 qq665 qq666
   have qq668 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq659 qq667 qq654
   have qq669 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq136 qq465 qq668
   have qq670 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨1, 0, 1369⟩) rfl
   have qq671 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 20, 0⟩) (⟨1, 0, 1369⟩) (⟨0, 2, 136⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq234) rfl
   have qq672 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨9, 0, 0⟩) (⟨1, 0, 1369⟩) (⟨9, 0, 1369⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq49) rfl
   have qq673 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1369⟩) (⟨1, 0, 1369⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq68) rfl
   let qq674 := RankCircuits.Cash.Proof.leaf ⟨9, 0, 1369⟩ qq49
   let qq675 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1369⟩ qq68
   have qq676 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq672 qq673 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq674 qq675)
   let qq677 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 136⟩ qq234
   let qq678 := RankCircuits.Cash.Proof.node qq674 qq675
   have qq679 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq671 qq676 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq677 qq678)
   have qq680 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1369⟩) (⟨0, 1, 1369⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq48) rfl
   have qq681 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 1369⟩) (⟨1, 0, 136⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq154) rfl
   have qq682 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 8, 0⟩) (⟨1, 0, 1369⟩) (⟨0, 4, 684⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq180) rfl
   let qq683 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 136⟩ qq154
   let qq684 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 684⟩ qq180
   have qq685 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq681 qq682 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq683 qq684)
   let qq686 := RankCircuits.Cash.Proof.node qq683 qq684
   let qq687 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1369⟩ qq48
   have qq688 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq685 qq680 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq686 qq687)
   have qq689 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq677 qq678) (RankCircuits.Cash.Proof.node qq686 qq687)
   have qq690 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq679 qq688 qq689
   have qq691 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq669 qq670 qq690
   have qq692 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq70 rfl
   let qq693 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq75
   have qq694 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq559 qq692 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq561 qq693)
   have qq695 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preR s.q _ _ _ 1 qq70) rfl
   have qq696 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq410 rfl
   let qq697 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq76
   let qq698 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq415
   have qq699 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq695 qq696 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq697 qq698)
   have qq700 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.node qq693 qq561) (RankCircuits.Cash.Proof.node qq697 qq698)
   have qq701 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq694 qq699 qq700
   have qq702 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq41 qq465 qq701
   have qq703 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨1, 0, 2739⟩) rfl
   have qq704 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 2739⟩) (⟨1, 0, 1369⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq76) rfl
   have qq705 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2739⟩) (⟨0, 1, 2739⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq415) rfl
   let qq706 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1369⟩ qq76
   let qq707 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 2739⟩ qq415
   have qq708 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq704 qq705 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq706 qq707)
   have qq709 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2739⟩) (⟨1, 0, 2739⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq75) rfl
   have qq710 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2739⟩) (⟨0, 1, 2739⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq560) rfl
   let qq711 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 2739⟩ qq75
   let qq712 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 2739⟩ qq560
   have qq713 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq709 qq710 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq711 qq712)
   have qq714 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq706 qq707) (RankCircuits.Cash.Proof.node qq711 qq712)
   have qq715 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq708 qq713 qq714
   have qq716 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq702 qq703 qq715
   let qq717 := RankCircuits.Cash.Proof.node qq707 qq675
   have qq718 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq675 qq707) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq674 qq717)
   let qq719 := RankCircuits.Cash.Proof.node qq706 qq677
   let qq720 := RankCircuits.Cash.Proof.node qq674 qq717
   have qq721 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq677 qq706) qq718 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq719 qq720)
   let qq722 := RankCircuits.Cash.Proof.node qq683 qq711
   let qq723 := RankCircuits.Cash.Proof.node qq684 qq712
   have qq724 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq683 qq711) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq684 qq712) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq722 qq723)
   let qq725 := RankCircuits.Cash.Proof.node qq722 qq723
   have qq726 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq724 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq725 qq687)
   have qq727 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq719 qq720) (RankCircuits.Cash.Proof.node qq725 qq687)
   have qq728 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq721 qq726 qq727
   have qq729 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq691 qq716 qq728
   have qq730 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq76 (⟨1, 0, 2739⟩) (⟨1, 0, 1369⟩) (⟨3, 0, 2739⟩) rfl
   let qq731 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 2739⟩ qq76
   have qq732 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq730 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq731 qq633)
   have qq733 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq234 (⟨13, 0, 136⟩) (⟨0, 2, 136⟩) (⟨11, 0, 136⟩) rfl
   let qq734 := RankCircuits.Cash.Proof.leaf ⟨11, 0, 136⟩ qq234
   have qq735 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq733 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq734 qq572)
   let qq736 := RankCircuits.Cash.Proof.node qq731 qq633
   let qq737 := RankCircuits.Cash.Proof.node qq734 qq572
   have qq738 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq732 qq735 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq736 qq737)
   have qq739 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq49 (⟨13, 0, 136⟩) (⟨9, 0, 1369⟩) (⟨139, 0, 1369⟩) rfl
   have qq740 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq415 (⟨1, 0, 2739⟩) (⟨0, 1, 2739⟩) rfl
   have qq741 := @RankCircuits.Cash.Proof.right0 ℝ _ qq707 qq675 qq575 RankCircuits.Cash.Proof.z qq675 qq740 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq675)
   let qq742 := RankCircuits.Cash.Proof.leaf ⟨139, 0, 1369⟩ qq49
   have qq743 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq739 qq741 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq742 qq675)
   have qq744 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq736 qq737) (RankCircuits.Cash.Proof.node qq742 qq675)
   have qq745 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq738 qq743 qq744
   have qq746 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq154 (⟨0, 78, 136⟩) (⟨1, 0, 136⟩) (⟨0, 77, 136⟩) rfl
   have qq747 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq75 (⟨0, 1, 2739⟩) (⟨1, 0, 2739⟩) rfl
   let qq748 := RankCircuits.Cash.Proof.leaf ⟨0, 77, 136⟩ qq154
   have qq749 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq746 qq747 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq748)
   have qq750 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq180 (⟨0, 13, 136⟩) (⟨0, 4, 684⟩) (⟨0, 69, 684⟩) rfl
   have qq751 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq560 (⟨0, 3, 1369⟩) (⟨0, 1, 2739⟩) (⟨0, 7, 2739⟩) rfl
   let qq752 := RankCircuits.Cash.Proof.leaf ⟨0, 69, 684⟩ qq180
   let qq753 := RankCircuits.Cash.Proof.leaf ⟨0, 7, 2739⟩ qq560
   have qq754 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq750 qq751 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq752 qq753)
   let qq755 := RankCircuits.Cash.Proof.node qq752 qq753
   have qq756 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq749 qq754 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq748 qq755)
   have qq757 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq748 qq755) (RankCircuits.Cash.Proof.node qq687 qq371)
   have qq758 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq756 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq371 qq687) qq757
   have qq759 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq745 qq758 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq761 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.q)
   have qq762 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 1 qq122) rfl
   have qq763 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq761 qq762
   have qq764 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 2 qq15) rfl
   have qq765 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq763 qq10 qq764
   have qq766 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq87 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq767 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq765 (RankCircuits.Cash.Proof.normNeg _ _ _ qq82 qq766) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq768 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq767 qqi2
   have qq769 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 2 qq44) rfl
   have qq770 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq92 rfl
   have qq771 := @RankCircuits.Cash.Proof.ajs ℝ qq2 qq155 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq98)
   have qq772 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq769 qq770 qq771
   have qq773 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq768 qq42 qq772
   have qq774 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq98) rfl
   have qq775 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq154) rfl
   let qq776 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 9⟩ qq98
   let qq777 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 9⟩ qq154
   have qq778 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq774 qq775 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq776 qq777)
   have qq779 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq773 qq107 qq778
   have qq780 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) qq56 rfl
   have qq781 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq19) (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq59)
   have qq782 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq20 qq780 qq781
   have qq783 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq136 qq41 qq782
   have qq784 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq59) rfl
   let qq785 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq59
   have qq786 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq784 qq113 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq785 qq116)
   have qq787 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq783 qq107 qq786
   have qq788 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq180) rfl
   have qq789 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq788 qq158 (@RankCircuits.Cash.Proof.aj ℝ _ _ qq147)
   have qq790 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 1 qq70) rfl
   have qq791 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 1 qq410) (@Eq.refl Bool true)
   let qq792 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq431
   have qq793 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq790 qq791 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq792 qq561)
   let qq794 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq180
   let qq795 := RankCircuits.Cash.Proof.node qq794 qq561
   let qq796 := RankCircuits.Cash.Proof.node qq147 qq792
   have qq797 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq794 qq561) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq147 qq792) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq795 qq796)
   have qq798 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq789 qq793 qq797
   have qq799 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq68) rfl
   have qq800 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq157 qq799 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq146 qq185)
   have qq801 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 1 qq70) rfl
   let qq802 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq416
   let qq803 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq76
   have qq804 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq411 qq801 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq802 qq803)
   let qq805 := RankCircuits.Cash.Proof.node qq146 qq185
   let qq806 := RankCircuits.Cash.Proof.node qq803 qq802
   have qq807 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq800 qq804 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq805 qq806)
   have qq808 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq806 qq805) (RankCircuits.Cash.Proof.node qq795 qq796)
   have qq809 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq807 qq798 qq808
   have qq810 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left qq64 qq67) qq809
   have qq811 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 7, 2739⟩) (⟨0, 7, 2739⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq76) rfl
   have qq812 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 7, 2739⟩) (⟨7, 0, 2739⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq416) rfl
   let qq813 := RankCircuits.Cash.Proof.leaf ⟨0, 7, 2739⟩ qq76
   let qq814 := RankCircuits.Cash.Proof.leaf ⟨7, 0, 2739⟩ qq416
   have qq815 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq811 qq812 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq813 qq814)
   have qq816 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 7, 2739⟩) (⟨0, 7, 2739⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq49) rfl
   have qq817 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 7, 2739⟩) (⟨7, 0, 2739⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq68) rfl
   let qq818 := RankCircuits.Cash.Proof.leaf ⟨0, 7, 2739⟩ qq49
   let qq819 := RankCircuits.Cash.Proof.leaf ⟨7, 0, 2739⟩ qq68
   have qq820 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq816 qq817 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq818 qq819)
   let qq821 := RankCircuits.Cash.Proof.node qq813 qq814
   let qq822 := RankCircuits.Cash.Proof.node qq818 qq819
   have qq823 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq815 qq820 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq821 qq822)
   have qq824 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 7, 2739⟩) (⟨7, 0, 1369⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq180) rfl
   have qq825 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 7, 2739⟩) (⟨7, 0, 2739⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq560) rfl
   let qq826 := RankCircuits.Cash.Proof.leaf ⟨7, 0, 1369⟩ qq180
   let qq827 := RankCircuits.Cash.Proof.leaf ⟨7, 0, 2739⟩ qq560
   have qq828 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq824 qq825 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq826 qq827)
   have qq829 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 7, 2739⟩) (⟨0, 7, 2739⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq48) rfl
   have qq830 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 7, 2739⟩) (⟨0, 7, 1369⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq431) rfl
   let qq831 := RankCircuits.Cash.Proof.leaf ⟨0, 7, 2739⟩ qq48
   let qq832 := RankCircuits.Cash.Proof.leaf ⟨0, 7, 1369⟩ qq431
   have qq833 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq829 qq830 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq831 qq832)
   let qq834 := RankCircuits.Cash.Proof.node qq826 qq827
   let qq835 := RankCircuits.Cash.Proof.node qq831 qq832
   have qq836 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq828 qq833 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq834 qq835)
   have qq837 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq821 qq822) (RankCircuits.Cash.Proof.node qq834 qq835)
   have qq838 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq823 qq836 qq837
   let qq839 := RankCircuits.Cash.Proof.node qq818 qq785
   have qq840 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq785 qq818) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq839 qq819)
   let qq841 := RankCircuits.Cash.Proof.node qq839 qq819
   have qq842 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq840 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq821 qq841)
   let qq843 := RankCircuits.Cash.Proof.node qq831 qq116
   have qq844 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq116 qq831) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq843 qq832)
   let qq845 := RankCircuits.Cash.Proof.node qq843 qq832
   have qq846 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq844 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq834 qq845)
   have qq847 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq821 qq841) (RankCircuits.Cash.Proof.node qq834 qq845)
   have qq848 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq842 qq846 qq847
   have qq849 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq787 (RankCircuits.Cash.Proof.heqMul _ _ _ qq810 qq838) qq848
   let qq850 := RankCircuits.Cash.Proof.node qq814 qq776
   have qq851 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq776 qq814) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq813 qq850)
   let qq852 := RankCircuits.Cash.Proof.node qq813 qq850
   have qq853 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq851 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq852 qq841)
   let qq854 := RankCircuits.Cash.Proof.node qq777 qq834
   have qq855 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq2 qq777 qq834) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq854 qq845)
   have qq856 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq852 qq841) (RankCircuits.Cash.Proof.node qq854 qq845)
   have qq857 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq853 qq855 qq856
   have qq858 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq779 qq849 qq857
   have qq859 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq76 (⟨3, 0, 2739⟩) (⟨0, 7, 2739⟩) (⟨0, 1, 684⟩) rfl
   let qq860 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 684⟩ qq76
   have qq861 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq859 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq860 qq633)
   have qq862 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq416 (⟨1, 0, 2739⟩) (⟨7, 0, 2739⟩) (⟨2, 0, 684⟩) rfl
   let qq863 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 684⟩ qq416
   have qq864 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq862 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq734 qq863)
   let qq865 := RankCircuits.Cash.Proof.node qq734 qq863
   have qq866 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq864 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq865 qq776)
   let qq867 := RankCircuits.Cash.Proof.node qq860 qq633
   let qq868 := RankCircuits.Cash.Proof.node qq865 qq776
   have qq869 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq861 qq866 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq867 qq868)
   have qq870 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq68 (⟨1, 0, 1369⟩) (⟨7, 0, 2739⟩) (⟨9, 0, 2739⟩) rfl
   have qq871 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq49 (⟨139, 0, 1369⟩) (⟨0, 7, 2739⟩) (⟨271, 0, 2739⟩) rfl
   let qq872 := RankCircuits.Cash.Proof.leaf ⟨271, 0, 2739⟩ qq49
   have qq873 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq871 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq872 qq785)
   let qq874 := RankCircuits.Cash.Proof.node qq872 qq785
   let qq875 := RankCircuits.Cash.Proof.leaf ⟨9, 0, 2739⟩ qq68
   have qq876 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq873 qq870 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq874 qq875)
   let qq877 := RankCircuits.Cash.Proof.node qq867 qq868
   let qq878 := RankCircuits.Cash.Proof.node qq874 qq875
   have qq879 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq869 qq876 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq877 qq878)
   have qq880 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq154 (⟨0, 77, 136⟩) (⟨1, 0, 9⟩) (⟨0, 633, 1369⟩) rfl
   have qq881 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq180 (⟨0, 69, 684⟩) (⟨7, 0, 1369⟩) (⟨0, 131, 1369⟩) rfl
   have qq882 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq560 (⟨0, 7, 2739⟩) (⟨7, 0, 2739⟩) rfl
   let qq883 := RankCircuits.Cash.Proof.leaf ⟨0, 131, 1369⟩ qq180
   have qq884 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq881 qq882 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq883)
   let qq885 := RankCircuits.Cash.Proof.leaf ⟨0, 633, 1369⟩ qq154
   have qq886 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq880 qq884 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq885 qq883)
   have qq887 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq48 (⟨0, 1, 1369⟩) (⟨0, 7, 2739⟩) (⟨0, 9, 2739⟩) rfl
   have qq888 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq19 (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
   have qq889 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq887 qq888 (@RankCircuits.Cash.Proof.azr ℝ _ _)
   let qq890 := RankCircuits.Cash.Proof.leaf ⟨0, 9, 2739⟩ qq48
   have qq891 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq889 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq890 qq832)
   let qq892 := RankCircuits.Cash.Proof.node qq885 qq883
   let qq893 := RankCircuits.Cash.Proof.node qq890 qq832
   have qq894 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq886 qq891 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq892 qq893)
   have qq895 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq879 qq894 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq897 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq76 (⟨1, 0, 684⟩) (⟨0, 1, 684⟩) rfl
   have qq898 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have qq899 := @RankCircuits.Cash.Proof.left1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq507 qq860 RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq897 qq898
   have qq900 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq96 (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
   have qq901 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq232 (⟨0, 13, 136⟩) (⟨13, 0, 136⟩) rfl
   have qq902 := @RankCircuits.Cash.Proof.both ℝ _ qq110 qq385 qq546 qq606 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq900 qq901 qq4
   have qq903 := @RankCircuits.Cash.Proof.both ℝ _ qq510 qq387 qq860 qq633 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq899 qq902 qq898
   have qq904 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq234 (⟨0, 11, 136⟩) (⟨11, 0, 136⟩) rfl
   have qq905 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq416 (⟨0, 2, 684⟩) (⟨2, 0, 684⟩) rfl
   have qq906 := @RankCircuits.Cash.Proof.both ℝ _ qq267 qq418 qq734 qq863 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq904 qq905 qq4
   have qq907 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq98 (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) rfl
   have qq908 := @RankCircuits.Cash.Proof.both ℝ _ qq512 qq111 qq865 qq776 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq906 qq907 qq4
   have qq909 := @RankCircuits.Cash.Proof.both ℝ _ qq514 qq515 qq867 qq868 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq903 qq908 qq898
   have qq910 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq49 (⟨0, 271, 2739⟩) (⟨271, 0, 2739⟩) rfl
   have qq911 := @RankCircuits.Cash.Proof.both ℝ _ qq519 qq423 qq872 qq785 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq910 qq60 qq4
   have qq912 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq68 (⟨0, 9, 2739⟩) (⟨9, 0, 2739⟩) rfl
   have qq913 := @RankCircuits.Cash.Proof.both ℝ _ qq521 qq522 qq874 qq875 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq911 qq912 qq4
   have qq914 := @RankCircuits.Cash.Proof.both ℝ _ qq524 qq525 qq877 qq878 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq909 qq913 qq898
   have qq915 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq154 (⟨633, 0, 1369⟩) (⟨0, 633, 1369⟩) rfl
   have qq916 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq180 (⟨131, 0, 1369⟩) (⟨0, 131, 1369⟩) rfl
   have qq917 := @RankCircuits.Cash.Proof.both ℝ _ qq397 qq528 qq885 qq883 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq915 qq916 qq4
   have qq918 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq48 (⟨9, 0, 2739⟩) (⟨0, 9, 2739⟩) rfl
   have qq919 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq431 (⟨7, 0, 1369⟩) (⟨0, 7, 1369⟩) rfl
   have qq920 := @RankCircuits.Cash.Proof.both ℝ _ qq531 qq445 qq890 qq832 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq918 qq919 qq4
   have qq921 := @RankCircuits.Cash.Proof.both ℝ _ qq533 qq534 qq892 qq893 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq917 qq920 qq4
   have qq922 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node qq524 qq525) (RankCircuits.Cash.Proof.node qq533 qq534) (RankCircuits.Cash.Proof.node qq877 qq878) (RankCircuits.Cash.Proof.node qq892 qq893)
     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq914 qq921 qq898
   have qq925 := fun (qq1 : ¬(1 + s.q) * lc s ≤ (1 - s.q) * md s + loss s) => have qq198 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq197 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ qq1) :);
     have qq217 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq198 qq199 qq216 :); have qq262 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq136 qq217 qq261 :);
     have qq288 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq262 qq263 qq287 :);
     have qq301 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq120 qq288 qq300 :);
     have qq314 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq81 qq301 qq313 :);
     have qq408 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq314 qq383 qq407 :);
     have qq538 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq408 qq505 qq537 :);
     have qq566 := (RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq41 qq217 qq565 :); have qq584 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq566 qq567 qq583 :);
     have qq601 := (RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq9 qq217 qq600 :); have qq619 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq601 qq602 qq618 :);
     have qq632 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq584 qq619 qq631 :);
     have qq641 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq548 qq632 qq640 :);
     have qq760 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq641 qq729 qq759 :);
     have qq896 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq760 qq858 qq895 :);
     have qq923 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq538 qq896 qq922 :);
     have qq924 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq3 qq923 qq85 :); (RankCircuits.Cash.Proof.hfalse qq924 :)
   exact Classical.byContradiction qq925)

private theorem curve (a x : ℝ) (ha : 0 < a) : x ≤ a + 1/a*x^2 := by
  field_simp
  nlinarith [sq_nonneg (x-a)]

/-- Thus charge height deficit to drains and squared fluctuations
plus fixed loss. -/
theorem deficit (d u c : ℝ) (un : 0 ≤ u) :
    max (u+c-d) 0 ≤ u + s.slopeC*(c-s.lc)^2 + s.slopeD*(d-s.md)^2 + s.loss := by
  obtain ⟨cp,dp,_⟩ := s.rates
  obtain ⟨lp,mp⟩ := s.counts
  have qp := s.wet.q_pos
  have ap := lt_of_lt_of_le (by positivity) s.wet.high
  have dpos : 0 < s.md := by unfold md; positivity
  have cpos : 0 < s.lc := by unfold lc; positivity
  unfold slopeC slopeD
  refine max_le ?_ (by unfold loss; positivity)
  linarith only [curve (s.q*s.md) (-(d-s.md)) (by positivity),
    curve (s.q*s.lc) (c-s.lc) (by positivity), s.funding]

set_option maxHeartbeats 4000000 in
/-- Estimate total charge in expectation. -/
theorem mean_fee :
    n*s.U + s.slopeC * (l*(s.C*(s.C+1))) +
      s.slopeD * (m*(s.D*(s.D+1))) + s.loss ≤ 20 * s.q * l * s.a := by
  obtain ⟨q,ql,_,_,_,bp,_⟩ := s.wet
  obtain ⟨cp,dp,_⟩ := s.rates
  obtain ⟨lp,mp⟩ := s.counts
  rw [show s.slopeC * (l*(s.C*(s.C+1))) = (s.C+1)/s.q by
        unfold slopeC lc; field_simp,
      show s.slopeD * (m*(s.D*(s.D+1))) = (s.D+1)/s.q by
        unfold slopeD md; field_simp]
  have d : s.D ≤ s.C := by (set_option backward.isDefEq.respectTransparency false in
                            let qq2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                            have qq3 := @RankCircuits.Cash.Proof.azl ℝ qq2 RankCircuits.Cash.Proof.z
                            have qq4 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq3
                            let qq5 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (C s) 1 RankCircuits.Cash.Proof.eps)
                            have qq6 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 (C s)) qq4 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq5)
                            have qq7 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq6 cp
                            let qq8 := 1 + C s + s.b
                            have qq9 := @RankCircuits.Cash.Rules.div_rule ℝ qq2 (C s * s.b) qq8
                            let qq10 := RankCircuits.Cash.Proof.pre s.b 1 RankCircuits.Cash.Proof.eps
                            have qq11 := RankCircuits.Cash.Proof.preL (C s) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq10)
                            have qq12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq11 rfl
                            have qq13 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 (C s)) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.b) qq12
                            let qq14 := qq8⁻¹
                            let qq15 := RankCircuits.Cash.Proof.pre qq14 1 RankCircuits.Cash.Proof.eps
                            have qq16 := RankCircuits.Cash.Proof.preL s.b _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq15)
                            have qq17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL (C s) _ _ _ 1 qq16) (@Eq.refl Bool true)
                            have qq18 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq13 (@RankCircuits.Cash.Proof.normAtom ℝ _ _) qq17
                            have qq19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans qq9 qq18) qq4 (@RankCircuits.Cash.Proof.azr ℝ _ _)
                            have qq20 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq19 dp
                            let qq21 := RankCircuits.Cash.Proof.pre s.b 1 qq15
                            have qq22 := RankCircuits.Cash.Proof.preB (C s) _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq21)
                            have qq23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq22 (@Eq.refl Bool true)
                            have qq24 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq7 qq20 qq23
                            have qq25 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre (C s) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq26 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 (C s)) qq25
                            have qq27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans qq9 qq18) qq26 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have qq29 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq10)
                            have qq30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.b) qq4 qq29
                            have qq31 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq30 bp
                            have qq32 := @RankCircuits.Cash.Proof.preB ℝ _ s.b qq15 RankCircuits.Cash.Proof.eps qq15 1 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq15)
                            have qq33 := @RankCircuits.Cash.Proof.preL ℝ _ (C s) qq21 qq10 (RankCircuits.Cash.Proof.pre s.b 2 qq15) 1 qq32
                            have qq34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq33 (@Eq.refl Bool true)
                            have qq35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq11 rfl
                            have qq36 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq34 qq35 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                            have qq40 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ qq5 _ (@RankCircuits.Cash.Proof.normOne ℝ _) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 (C s))
                              (@RankCircuits.Cash.Proof.aj ℝ _ _ qq5)) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.b) (@RankCircuits.Cash.Proof.left0 ℝ _ _ qq5 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                              (@RankCircuits.Cash.Proof.aj ℝ _ _ qq5))
                            have qq41 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq42 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq43 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq41 qq42 qq3
                            have qq44 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq43 qq25 qq3
                            have qq45 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) (RankCircuits.Cash.Proof.normNeg _ _ _ qq40 qq44) (@RankCircuits.Cash.Proof.azl ℝ _ _)
                            have qq47 := fun (qq39 : qq8 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq45 qq39
                            have qq49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq15) rfl
                            have qq50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq16 rfl
                            let qq51 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq15
                            let qq52 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq21
                            have qq53 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq49 qq50 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq51 qq52)
                            have qq54 := RankCircuits.Cash.Proof.preL (C s) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq15)
                            have qq55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq54 (@Eq.refl Bool true)
                            let qq56 := RankCircuits.Cash.Proof.pre (C s) 1 qq15
                            have qq57 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq51 qq52) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq56)
                            have qq58 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq53 qq55 qq57
                            have qq59 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq40 (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq14) qq58
                            have qq60 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq61 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq62 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq63 := @RankCircuits.Cash.Proof.both ℝ _ qq51 qq52 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq15) (RankCircuits.Cash.Proof.leaf
                              ⟨0, 1, 0⟩ qq21) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq61 qq62 qq3
                            have qq64 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq63 qq60 qq3
                            have qq65 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) (RankCircuits.Cash.Proof.normNeg _ _ _ qq59 qq64) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
                              (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                            have qq67 := fun (qq48 : qq8 * qq14 = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq65 qq48
                            have qq68 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ qq2 qq8)
                            have qq69 := Or.imp qq47 qq67 (And.right (And.right (And.right qq68)))
                            have qq71 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                            have qq72 := @RankCircuits.Cash.Proof.epsL ℝ qq2 RankCircuits.Cash.Proof.eps
                            have qq73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) qq72 rfl
                            have qq74 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq2 10) qq73
                            have qq75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) qq72 rfl
                            have qq76 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq74 qq75
                            have qq77 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq2 1 10) qq76
                            let qq78 := RankCircuits.Cash.Proof.pre s.q 1 RankCircuits.Cash.Proof.eps
                            have qq79 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq80 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.q) qq79
                            have qq81 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 9⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq78)
                            have qq82 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq77 qq80 qq81
                            have qq83 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq82 ql
                            have qq84 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨10, 0, 0⟩) rfl
                            have qq85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) qq72 rfl
                            have qq86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq78) rfl
                            have qq87 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq78)
                            have qq88 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq85 qq86 qq87
                            have qq89 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq83 qq84 qq88
                            have qq90 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq89 qq31 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                              (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                            have qq91 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq78)
                            have qq92 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 s.q) qq4 qq91
                            have qq93 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq92 q
                            have qq94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq78) rfl
                            have qq95 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq93 qq84 qq94
                            have qq96 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq5 (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ qq78)
                            have qq97 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq7 qq95 qq96
                            have qq98 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq90 qq97 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ qq5 _
                              (@RankCircuits.Cash.Proof.right1 ℝ _ qq5 _ _ _ qq5 (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq78 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ qq2 qq5)) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq5))
                            have qq100 := fun (qq70 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                              ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq10)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (C s) 1 RankCircuits.Cash.Proof.eps)))) =>
                              have qq99 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq70 qq98 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ qq5 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                              (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq10 _ _ (@Eq.refl Bool true)) qq3) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) qq3) :);
                              (RankCircuits.Cash.Proof.hfalse qq99 :)
                            let qq101 := RankCircuits.Cash.Proof.pre (C s) 1 qq10
                            have qq102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq101) rfl
                            have qq103 := RankCircuits.Cash.Proof.preR s.b _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq15)
                            have qq104 := @RankCircuits.Cash.Proof.preR ℝ _ (C s) qq15 qq10 qq21 1 qq103
                            have qq105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq104 (@Eq.refl Bool true)
                            let qq106 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq101
                            let qq107 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (C s) 1 qq21)
                            have qq108 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq102 qq105 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq106 qq107)
                            have qq109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR (C s) _ _ _ 1 qq32) (@Eq.refl Bool true)
                            let qq110 := RankCircuits.Cash.Proof.node qq107 qq106
                            let qq111 := RankCircuits.Cash.Proof.pre (C s) 1 (RankCircuits.Cash.Proof.pre s.b 2 qq15)
                            let qq112 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq111
                            have qq113 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq108 qq109 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq110 qq112)
                            have qq114 := RankCircuits.Cash.Proof.preB (C s) _ _ _ 1 1 qq103
                            have qq115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq114 (@Eq.refl Bool true)
                            let qq116 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (C s) 2 qq21)
                            have qq117 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.node qq110 qq112) qq116
                            have qq118 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq113 qq115 qq117
                            have qq119 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left qq69 qq100) qq118
                            have qq120 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq101 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have qq121 := @RankCircuits.Cash.Proof.right1 ℝ _ qq107 qq106 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq101) RankCircuits.Cash.Proof.z qq107 qq120 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq107)
                            have qq122 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq111 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq123 := @RankCircuits.Cash.Proof.left1 ℝ _ qq5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq111) qq112 RankCircuits.Cash.Proof.z qq5 qq122 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq5)
                            have qq124 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq121 qq123 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq107 qq5)
                            have qq125 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq116 (RankCircuits.Cash.Proof.node qq107 qq5)
                            have qq126 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq124 qq125
                            have qq130 := fun (qq1 : ¬D s ≤ C s) => have qq28 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq27 (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :);
                              have qq37 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq28 qq31 qq36 :); have qq38 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq7 qq37
                              (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ qq5 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ qq5 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                              have qq127 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq38 qq119 qq126 :); have qq128 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq28 qq127
                              (@RankCircuits.Cash.Proof.right1 ℝ _ qq116 _ _ _ qq116 (@RankCircuits.Cash.Proof.both ℝ _ _ _ qq107 qq5 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                              (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) qq3) (@RankCircuits.Cash.Proof.azr ℝ _ qq116)) :);
                              have qq129 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq24 qq128 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) :);
                              (RankCircuits.Cash.Proof.hfalse qq129 :)
                            exact Classical.byContradiction qq130)
  have c : s.C + 1 ≤ 2*s.a := by (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qqi1 _ _
                                  have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  let qq3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                  have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                  have qq5 := @RankCircuits.Cash.Proof.epsL ℝ qq3 RankCircuits.Cash.Proof.eps
                                  have qq6 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) qq5 rfl
                                  have qq7 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq3 10) qq6
                                  have qq8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) qq5 rfl
                                  have qq9 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) qq7 qq8
                                  have qq10 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq3 1 10) qq9
                                  let qq11 := RankCircuits.Cash.Proof.pre s.q 1 RankCircuits.Cash.Proof.eps
                                  have qq12 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have qq13 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.q) qq12
                                  let qq14 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq11
                                  have qq15 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 9⟩ RankCircuits.Cash.Proof.eps) qq14
                                  have qq16 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq10 qq13 qq15
                                  have qq17 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq16 ql
                                  have qq18 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨10, 0, 0⟩) rfl
                                  have qq19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) qq5 rfl
                                  have qq20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq11) rfl
                                  have qq21 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq11)
                                  have qq22 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq19 qq20 qq21
                                  have qq23 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq17 qq18 qq22
                                  let qq24 := RankCircuits.Cash.Proof.pre s.q⁻¹ 1 RankCircuits.Cash.Proof.eps
                                  have qq25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq24) rfl
                                  have qq26 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 (s.q⁻¹)) qq25
                                  have qq27 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq3 1 s.q) qq26
                                  have qq28 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have qq29 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.a) (RankCircuits.Cash.Proof.normNeg _ _ _ qq27 qq28) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                  have qq30 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq29 qqi1
                                  let qq31 := RankCircuits.Cash.Proof.pre s.a 1 RankCircuits.Cash.Proof.eps
                                  have qq32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq31) rfl
                                  have qq33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq24) rfl
                                  have qq34 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq32 qq33 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                  have qq35 := RankCircuits.Cash.Proof.preR s.a _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq11)
                                  have qq36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) qq35 rfl
                                  have qq37 := RankCircuits.Cash.Proof.preL s.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq24)
                                  have qq38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) qq37 rfl
                                  let qq39 := RankCircuits.Cash.Proof.pre s.a 1 qq11
                                  let qq40 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq39
                                  let qq41 := RankCircuits.Cash.Proof.pre s.q 1 qq24
                                  let qq42 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ qq41
                                  have qq43 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq36 qq38 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq40 qq42)
                                  let qq44 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq31
                                  have qq45 := @RankCircuits.Cash.Proof.ajs ℝ qq3 (RankCircuits.Cash.Proof.node qq44 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq24)) (RankCircuits.Cash.Proof.node qq42 qq40)
                                  have qq46 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq34 qq43 qq45
                                  have qq47 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq23 qq30 qq46
                                  have qq48 := @RankCircuits.Cash.Proof.azl ℝ qq3 RankCircuits.Cash.Proof.z
                                  have qq49 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq3) qq48
                                  let qq50 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq11
                                  have qq51 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.q) qq49 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq50)
                                  have qq52 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq51 q
                                  have qq53 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨11, 0, 0⟩) rfl
                                  have qq54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨11, 0, 0⟩) (⟨11, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq11) rfl
                                  have qq55 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq52 qq53 qq54
                                  have qq56 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq11 (⟨0, 10, 0⟩) (⟨11, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have qq57 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq50
                                  have qq58 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq56 qq57
                                  have qq59 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq23 qq55 qq58
                                  have qq60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq5 rfl
                                  have qq61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq11) rfl
                                  have qq62 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq60 qq61 qq21
                                  have qq63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq11) rfl
                                  have qq64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 1 qq5) rfl
                                  let qq65 := RankCircuits.Cash.Proof.pre s.q 2 RankCircuits.Cash.Proof.eps
                                  have qq66 := @RankCircuits.Cash.Proof.ajs ℝ qq3 qq50 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq65)
                                  have qq67 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq63 qq64 qq66
                                  have qq68 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq65)
                                  have qq69 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq11 (⟨0, 10, 0⟩) (⟨1, 0, 0⟩) (⟨0, 9, 0⟩) rfl
                                  have qq70 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq68 qq69 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                  have qq71 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq62 qq67 qq70
                                  have qq72 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq59 qq23 qq71
                                  have qq73 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨80, 0, 0⟩) rfl
                                  have qq74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 9, 0⟩) (⟨80, 0, 0⟩) (⟨0, 720, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq11) rfl
                                  have qq75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨80, 0, 0⟩) (⟨80, 0, 0⟩) qq5 rfl
                                  have qq76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨80, 0, 0⟩) (⟨0, 800, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq65) rfl
                                  have qq77 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨80, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 800, 0⟩ qq65)
                                  have qq78 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq75 qq76 qq77
                                  have qq79 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨80, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 800, 0⟩ qq65))
                                    (RankCircuits.Cash.Proof.leaf ⟨0, 720, 0⟩ qq11)
                                  have qq80 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq78 qq74 qq79
                                  have qq81 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq72 qq73 qq80
                                  have qq82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 1 qq5) rfl
                                  have qq83 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq52 qq52 qq82
                                  have qq84 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨8000, 0, 0⟩) rfl
                                  have qq85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8000, 0, 0⟩) (⟨8000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq65) rfl
                                  have qq86 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq83 qq84 qq85
                                  have qq87 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq65 (⟨0, 800, 0⟩) (⟨8000, 0, 0⟩) (⟨7200, 0, 0⟩) rfl
                                  have qq88 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨80, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨7200, 0, 0⟩ qq65)
                                  have qq89 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq87 qq88
                                  have qq90 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨80, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨7200, 0, 0⟩ qq65))
                                    (RankCircuits.Cash.Proof.leaf ⟨0, 720, 0⟩ qq11)
                                  have qq91 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq89 qq90
                                  have qq92 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq81 qq86 qq91
                                  have qq93 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨720, 0, 0⟩) rfl
                                  have qq94 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq52 qq23 qq67
                                  have qq95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨720, 0, 0⟩) (⟨0, 7200, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq65) rfl
                                  have qq96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨720, 0, 0⟩) (⟨720, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq11) rfl
                                  have qq97 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 7200, 0⟩ qq65) (RankCircuits.Cash.Proof.leaf ⟨720, 0, 0⟩ qq11)
                                  have qq98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq95 qq96 qq97
                                  have qq99 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq94 qq93 qq98
                                  have qq100 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq65 (⟨7200, 0, 0⟩) (⟨0, 7200, 0⟩) rfl
                                  have qq101 := @RankCircuits.Cash.Proof.azr ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨80, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                  have qq102 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq100 qq101
                                  have qq103 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq11 (⟨0, 720, 0⟩) (⟨720, 0, 0⟩) rfl
                                  have qq104 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq102 qq103 qq101
                                  have qq105 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq92 qq99 qq104
                                  have qq107 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq3) qq13 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq14)
                                  have qq109 := fun (qq106 : s.q = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq107 qq106
                                  have qq111 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have qq112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq37 rfl
                                  let qq113 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq24
                                  have qq114 := @RankCircuits.Cash.Proof.normMul ℝ _ s.q (s.q⁻¹) qq50 qq113 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq41) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.q) (@RankCircuits.Cash.Proof.normAtom ℝ qq3
                                    (s.q⁻¹)) qq112
                                  have qq115 := RankCircuits.Cash.Proof.normNeg _ _ _ qq114 qq111
                                  have qq116 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq41)
                                  have qq117 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) qq115 qq116
                                  have qq119 := fun (qq110 : s.q * s.q⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq117 qq110
                                  have qq120 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ qq3 s.q)
                                  have qq121 := Or.imp qq109 qq119 (And.right (And.right (And.right qq120)))
                                  have qq123 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have qq125 := fun (qq122 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq qq14) => have qq124 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq122 qq52 qq123 :);
                                    (RankCircuits.Cash.Proof.hfalse qq124 :)
                                  have qq126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 90, 0⟩) (⟨0, 90, 0⟩) qq5 rfl
                                  have qq127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 90, 0⟩) (⟨90, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq41) (@Eq.refl Bool true)
                                  let qq128 := RankCircuits.Cash.Proof.leaf ⟨90, 0, 0⟩ qq41
                                  have qq129 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 90, 0⟩ RankCircuits.Cash.Proof.eps) qq128
                                  have qq130 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq126 qq127 qq129
                                  have qq131 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left qq121 qq125) qq130
                                  have qq132 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.q) qq57
                                  have qq133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq35 rfl
                                  have qq134 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq32 qq133 (@RankCircuits.Cash.Proof.ajs ℝ _ qq44 _)
                                  have qq135 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq132 (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.a) qq134
                                  let qq136 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq39
                                  have qq137 := @RankCircuits.Cash.Proof.ajs ℝ qq3 (RankCircuits.Cash.Proof.node qq136 qq44) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                  have qq138 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq135 (@RankCircuits.Cash.Proof.normOne ℝ qq3) qq137
                                  have qq139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq31) rfl
                                  have qq140 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq3 2) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.a) qq139
                                  have qq141 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq31 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                  have qq142 := RankCircuits.Cash.Proof.normNeg _ _ _ qq140 qq141
                                  have qq143 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq31 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                  let qq144 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq31
                                  let qq145 := RankCircuits.Cash.Proof.node qq136 qq144
                                  have qq146 := @RankCircuits.Cash.Proof.left1 ℝ _ qq136 qq44 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq31) qq144 qq145 qq143 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq136 qq144)
                                  have qq147 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq145
                                  have qq148 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq146 qq147
                                  have qq149 := RankCircuits.Cash.Proof.normSub (C s + 1) _ _ _ _ qq138 qq142 qq148
                                  have qq151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) qq5 rfl
                                  have qq152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq39) rfl
                                  have qq153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq31) rfl
                                  have qq154 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq152 qq153 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                  let qq155 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ qq39
                                  let qq156 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq31
                                  have qq157 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node qq155 qq156)
                                  have qq158 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq151 qq154 qq157
                                  have qq160 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 RankCircuits.Cash.Proof.eps (⟨0, 90, 0⟩) (⟨10, 0, 0⟩) (⟨0, 80, 0⟩) rfl
                                  let qq161 := RankCircuits.Cash.Proof.node qq128 qq155
                                  have qq162 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq3 qq128 qq155) (@RankCircuits.Cash.Proof.aj ℝ qq3 qq161 qq156)
                                  have qq163 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 80, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node qq161 qq156)
                                  have qq164 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq160 qq162 qq163
                                  have qq166 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨9, 0, 0⟩) rfl
                                  have qq167 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9, 0, 0⟩) (⟨9, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq31) rfl
                                  have qq168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨9, 0, 0⟩) (⟨0, 9, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq24) rfl
                                  have qq169 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq167 qq168 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                  have qq170 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq30 qq166 qq169
                                  have qq172 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq3) qq48
                                  have qq173 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 (s.q⁻¹)) qq172 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq113)
                                  have qq175 := fun (qq171 : 0 < s.q⁻¹) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq173 qq171
                                  have qq178 := fun (qq176 : s.q ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq107 qq176
                                  have qq181 := fun (qq179 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge qq14) => have qq180 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq179 qq52 qq123 :);
                                    (RankCircuits.Cash.Proof.hfalse qq180 :)
                                  have qq182 := Or.resolve_right (Or.imp qq175 qq178 (And.left (And.right qq120))) qq181
                                  have qq183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) qq37 rfl
                                  let qq184 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq41
                                  have qq185 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq25 qq183 (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq113 qq184)
                                  have qq186 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq23 qq182 qq185
                                  have qq187 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) (⟨0, 100, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq41) rfl
                                  have qq188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq24) rfl
                                  let qq189 := RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ qq41
                                  have qq190 := @RankCircuits.Cash.Proof.aj ℝ qq3 qq189 (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ qq24)
                                  have qq191 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq187 qq188 qq190
                                  have qq192 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq186 qq18 qq191
                                  have qq193 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq24 (⟨0, 9, 0⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                  let qq194 := RankCircuits.Cash.Proof.leaf ⟨9, 0, 0⟩ qq31
                                  let qq195 := RankCircuits.Cash.Proof.node qq194 qq113
                                  have qq196 := @RankCircuits.Cash.Proof.left1 ℝ _ qq194 (RankCircuits.Cash.Proof.leaf ⟨0, 9, 0⟩ qq24) (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ qq24) qq113 qq195 qq193
                                    (@RankCircuits.Cash.Proof.aj ℝ qq3 qq194 qq113)
                                  have qq197 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq196 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq189 qq195)
                                  have qq198 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq170 qq192 qq197
                                  have qq199 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq41 (⟨90, 0, 0⟩) (⟨0, 100, 0⟩) (⟨0, 10, 0⟩) rfl
                                  let qq200 := RankCircuits.Cash.Proof.node qq184 qq155
                                  have qq201 := @RankCircuits.Cash.Proof.left0 ℝ _ qq128 qq155 qq189 qq184 qq200 qq199 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq184 qq155)
                                  have qq202 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 qq31 (⟨0, 10, 0⟩) (⟨9, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  let qq203 := RankCircuits.Cash.Proof.node qq144 qq113
                                  have qq204 := @RankCircuits.Cash.Proof.right0 ℝ _ qq194 qq113 qq156 qq144 qq203 qq202 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq144 qq113)
                                  have qq205 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq201 qq204 (@RankCircuits.Cash.Proof.aj ℝ qq3 qq200 qq203)
                                  have qq206 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 80, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node qq200 qq203)
                                  have qq207 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq205 qq206
                                  have qq211 := fun (qq1 : ¬C s + 1 ≤ 2 * s.a) => have qq150 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq149 (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :);
                                    have qq159 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq150 qq18 qq158 :); have qq165 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq131 qq159 qq164 :);
                                    have qq208 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq165 qq198 qq207 :);
                                    have qq209 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq105 qq208 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
                                    (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) :);
                                    have qq210 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq47 qq209 (@RankCircuits.Cash.Proof.both ℝ _ _ _ qq200 qq203 _ _ _
                                    (@RankCircuits.Cash.Proof.both ℝ _ qq42 qq40 qq184 qq155 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq41 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq39 _ _ (@Eq.refl Bool true)) qq48)
                                    (@RankCircuits.Cash.Proof.both ℝ _ qq44 _ qq144 qq113 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq31 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq24 _ _
                                    (@Eq.refl Bool true)) qq48) qq48) :); (RankCircuits.Cash.Proof.hfalse qq210 :)
                                  exact Classical.byContradiction qq211)
  have u : n * s.U ≤ 2*s.q*l*s.a := by
    rw [U, ← mul_div_assoc,div_le_iff₀ q]
    calc
      _ ≤ (s.q^2*l)*(2*s.a) := by gcongr; (set_option backward.isDefEq.respectTransparency false in
                                           have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           let qq3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                           have qq4 := @RankCircuits.Cash.Proof.epsL ℝ qq3 (RankCircuits.Cash.Proof.pre s.a 1 RankCircuits.Cash.Proof.eps)
                                           have qq5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq4 rfl
                                           have qq6 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq3 2) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 s.a) qq5
                                           have qq7 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 (RankCircuits.Cash.Proof.pre s.a 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                           have qq8 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                             (C s) 1 RankCircuits.Cash.Proof.eps))
                                           have qq9 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 (C s)) qq8
                                           have qq10 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                             (RankCircuits.Cash.Proof.pre (C s) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre s.a 1 RankCircuits.Cash.Proof.eps))
                                           have qq11 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq9 (RankCircuits.Cash.Proof.normNeg _ _ _ qq6 qq7) qq10
                                           have qq13 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have qq14 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 (RankCircuits.Cash.Proof.pre (C s) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have qq15 := @RankCircuits.Cash.Proof.azl ℝ qq3 RankCircuits.Cash.Proof.z
                                           have qq16 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq13 qq14 qq15
                                           have qq17 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 (C s)) (@RankCircuits.Cash.Proof.normOne ℝ qq3)
                                             (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) qq16
                                           have qq18 := @RankCircuits.Cash.Proof.ajs ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre s.a 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node
                                             (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (C s) 1 RankCircuits.Cash.Proof.eps)))
                                           have qq19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq6 qq17 qq18
                                           have qq20 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq19 c
                                           have qq22 := fun (qq1 : ¬1 + C s ≤ 2 * s.a) => have qq12 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq11 (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :);
                                             have qq21 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq12 qq20 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ qq16 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) qq15) :);
                                             (RankCircuits.Cash.Proof.hfalse qq21 :)
                                           exact Classical.byContradiction qq22)
      _ = _ := by ring
  have ex : (s.C+1)/s.q ≤ 2*s.q*l*s.a := by (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qqi1 qqi2 _ _ _
                                             have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             let qq4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                             let qq5 := RankCircuits.Cash.Proof.pre s.q 1 RankCircuits.Cash.Proof.eps
                                             have qq6 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq7 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 s.q) qq6
                                             have qq8 := @RankCircuits.Cash.Proof.azl ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq5)
                                             have qq9 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq4) qq7 qq8
                                             have qq11 := fun (qq3 : s.q = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq9 qq3
                                             let qq13 := RankCircuits.Cash.Proof.pre s.q⁻¹ 1 RankCircuits.Cash.Proof.eps
                                             have qq14 := RankCircuits.Cash.Proof.preL s.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq13)
                                             have qq15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq14 rfl
                                             have qq16 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 s.q) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 (s.q⁻¹)) qq15
                                             let qq17 := RankCircuits.Cash.Proof.pre s.q 1 qq13
                                             have qq18 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq4) (RankCircuits.Cash.Proof.normNeg _ _ _ qq16 qq18) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                             have qq21 := fun (qq12 : s.q * s.q⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq19 qq12
                                             have qq22 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ qq4 s.q)
                                             have qq23 := Or.imp qq11 qq21 (And.right (And.right (And.right qq22)))
                                             have qq25 := @RankCircuits.Cash.Proof.azl ℝ qq4 RankCircuits.Cash.Proof.z
                                             have qq26 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq4) qq25
                                             have qq27 := @RankCircuits.Cash.Proof.azr ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq5)
                                             have qq28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 s.q) qq26 qq27
                                             have qq29 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq28 q
                                             have qq30 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have qq32 := fun (qq24 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq5)) =>
                                               have qq31 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq24 qq29 qq30 :); (RankCircuits.Cash.Proof.hfalse qq31 :)
                                             let qq33 := RankCircuits.Cash.Proof.pre (D s) 1 RankCircuits.Cash.Proof.eps
                                             have qq34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq33) rfl
                                             have qq35 := RankCircuits.Cash.Proof.preL (s.q⁻¹) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq33)
                                             have qq36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 1 qq35) (@Eq.refl Bool true)
                                             let qq37 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq33
                                             let qq38 := RankCircuits.Cash.Proof.pre s.q 1 (RankCircuits.Cash.Proof.pre s.q⁻¹ 1 qq33)
                                             let qq39 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq38
                                             have qq40 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq34 qq36 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq37 qq39)
                                             have qq41 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left qq23 qq32) qq40
                                             have qq42 := @RankCircuits.Cash.Proof.normAtom ℝ qq4 (Nat.cast n)
                                             have qq43 := @RankCircuits.Cash.Proof.azl ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                             have qq44 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ qq4) (@RankCircuits.Cash.Proof.normOne ℝ qq4) qq43
                                             have qq45 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq46 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast 0) RankCircuits.Cash.Proof.eps) _ _ qq44 qq45
                                             let qq47 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps
                                             let qq48 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq47
                                             have qq49 := @RankCircuits.Cash.Proof.ajs ℝ qq4 qq48 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                             have qq50 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq42 qq46 qq49
                                             have qq51 := @RankCircuits.Cash.Proof.sendGap ℝ qq4 ℕ (RankCircuits.Cash.embeddingNat ℝ) 0 n rfl qqi1
                                             have qq52 := RankCircuits.Cash.Proof.certify _ _ _ _ qq50 qq51
                                             have qq53 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 (D s)) qq26 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq37)
                                             have qq54 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq53 dp
                                             have qq55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq33) rfl
                                             have qq56 := RankCircuits.Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq33)
                                             have qq57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq56 rfl
                                             have qq58 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq55 qq57 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                             have qq59 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq52 qq54 qq58
                                             have qq60 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 s.q)
                                             have qq61 := @RankCircuits.Cash.Proof.epsL ℝ qq4 RankCircuits.Cash.Proof.eps
                                             have qq62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB s.q _ _ _ 1 1 qq61) rfl
                                             have qq63 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq60 qq62
                                             have qq64 := @RankCircuits.Cash.Proof.normAtom ℝ qq4 (Nat.cast l)
                                             have qq65 := @RankCircuits.Cash.Proof.epsL ℝ qq4 (RankCircuits.Cash.Proof.pre (Nat.cast l) 1 RankCircuits.Cash.Proof.eps)
                                             have qq66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 2 qq65) rfl
                                             have qq67 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq63 qq64 qq66
                                             have qq68 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq69 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq67 (RankCircuits.Cash.Proof.normNeg _ _ _ qq42 qq68) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                             have qq70 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq69 qqi2
                                             have qq71 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq59 qq70 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                             let qq72 := RankCircuits.Cash.Proof.pre s.a 1 RankCircuits.Cash.Proof.eps
                                             have qq73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq72) rfl
                                             have qq74 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 2) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 s.a) qq73
                                             let qq75 := RankCircuits.Cash.Proof.pre (C s) 1 RankCircuits.Cash.Proof.eps
                                             have qq76 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq77 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq45 qq76 qq25
                                             have qq78 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normOne ℝ qq4)
                                               (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) qq77
                                             let qq79 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq72
                                             have qq80 := @RankCircuits.Cash.Proof.ajs ℝ qq4 qq79 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                             let qq81 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq75
                                             have qq82 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq79) qq81
                                             have qq83 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq80 qq82
                                             have qq84 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq74 qq78 qq83
                                             have qq85 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq84 c
                                             have qq86 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                             have qq87 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) qq79
                                             have qq88 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq86 qq87
                                             let qq89 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) qq79
                                             have qq90 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq88 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq89 qq48)
                                             let qq91 := RankCircuits.Cash.Proof.node qq89 qq48
                                             have qq92 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq90 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq91 qq81)
                                             have qq93 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq52 qq85 qq92
                                             have qq94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq47) rfl
                                             have qq95 := RankCircuits.Cash.Proof.preR s.a _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq47)
                                             have qq96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) qq95 rfl
                                             have qq97 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq94 qq96 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                             have qq98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq61 rfl
                                             have qq99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq72) rfl
                                             let qq100 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq72
                                             have qq101 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq100
                                             have qq102 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq98 qq99 qq101
                                             let qq103 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq100
                                             let qq104 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq47
                                             let qq105 := RankCircuits.Cash.Proof.pre s.a 1 qq47
                                             let qq106 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq105
                                             let qq107 := RankCircuits.Cash.Proof.node qq104 qq106
                                             have qq108 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq102 qq97 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq103 qq107)
                                             have qq109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq75) rfl
                                             have qq110 := RankCircuits.Cash.Proof.preR (C s) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq47)
                                             have qq111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq110 rfl
                                             have qq112 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq109 qq111 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                             let qq113 := RankCircuits.Cash.Proof.pre (C s) 1 qq47
                                             let qq114 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq113
                                             let qq115 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq75
                                             let qq116 := RankCircuits.Cash.Proof.node qq114 qq115
                                             have qq117 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq103 qq107) qq116
                                             have qq118 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq108 qq112 qq117
                                             have qq119 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq52 qq85 qq118
                                             have qq120 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                             have qq121 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq100
                                             have qq122 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq120 qq121
                                             let qq123 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq17
                                             let qq124 := RankCircuits.Cash.Proof.node qq106 qq123
                                             have qq125 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq4 qq106 qq123) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq104 qq124)
                                             let qq126 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq100
                                             let qq127 := RankCircuits.Cash.Proof.node qq104 qq124
                                             have qq128 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq122 qq125 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq126 qq127)
                                             let qq129 := RankCircuits.Cash.Proof.node qq126 qq127
                                             have qq130 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq128 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq129 qq116)
                                             have qq131 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq119 (Or.resolve_left qq23 qq32) qq130
                                             have qq132 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 RankCircuits.Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                             have qq133 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq72 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                             have qq134 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq132 qq133 qq25
                                             have qq135 := @RankCircuits.Cash.Proof.right0 ℝ _ qq104 qq124 qq48 RankCircuits.Cash.Proof.z qq124 qq68 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq124)
                                             have qq136 := @RankCircuits.Cash.Proof.both ℝ _ qq89 qq48 qq126 qq127 RankCircuits.Cash.Proof.z qq124 qq124 qq134 qq135 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq124)
                                             have qq137 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have qq138 := @RankCircuits.Cash.Proof.right1 ℝ _ qq114 qq115 qq81 RankCircuits.Cash.Proof.z qq114 qq137 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq114)
                                             have qq139 := @RankCircuits.Cash.Proof.both ℝ _ qq91 qq81 qq129 qq116 qq124 qq114 (RankCircuits.Cash.Proof.node qq124 qq114) qq136 qq138 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq124 qq114)
                                             have qq140 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq93 qq131 qq139
                                             have qq141 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq71 qq140 (@RankCircuits.Cash.Proof.both ℝ _ _ _ qq124 qq114 _ _ _
                                               (@RankCircuits.Cash.Proof.left1 ℝ _ _ qq104 qq124 qq127 _ (@RankCircuits.Cash.Proof.aj ℝ qq4 qq104 qq124) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq127))
                                               (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ qq114 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ qq114) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                             have qq142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq56 rfl
                                             have qq143 := RankCircuits.Cash.Proof.preL (Nat.cast l) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq33)
                                             have qq144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 2 qq143) rfl
                                             let qq145 := RankCircuits.Cash.Proof.pre s.q 2 (RankCircuits.Cash.Proof.pre (Nat.cast l) 1 qq33)
                                             let qq146 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq145
                                             let qq147 := RankCircuits.Cash.Proof.pre (Nat.cast n) 1 qq33
                                             let qq148 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq147
                                             have qq149 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq144 qq142 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq146 qq148)
                                             have qq150 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq70 qq54 qq149
                                             have qq151 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq152 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 (D s)) qq151
                                             let qq153 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq33
                                             have qq154 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 (C s)) qq152 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq115 qq153)
                                             have qq155 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq154 d
                                             have qq156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq33) rfl
                                             have qq157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq75) rfl
                                             have qq158 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq156 qq157 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq37 qq81)
                                             have qq159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq56 rfl
                                             have qq160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq110 rfl
                                             have qq161 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq159 qq160 (@RankCircuits.Cash.Proof.ajs ℝ _ qq148 _)
                                             let qq162 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq113
                                             have qq163 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq162 qq37) (RankCircuits.Cash.Proof.node qq81 qq148)
                                             have qq164 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq37 qq162) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq81 qq148) qq163
                                             have qq165 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq158 qq161 qq164
                                             have qq166 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq52 qq155 qq165
                                             let qq167 := RankCircuits.Cash.Proof.node qq162 qq146
                                             have qq168 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq146 qq162) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq167 qq37)
                                             have qq169 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq147 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                             let qq170 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq147
                                             have qq171 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq169 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq81 qq170)
                                             let qq172 := RankCircuits.Cash.Proof.node qq81 qq170
                                             have qq173 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq167 qq37) qq172
                                             have qq174 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq168 qq171 qq173
                                             have qq175 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq150 qq166 qq174
                                             have qq176 := @RankCircuits.Cash.Rules.div_rule ℝ qq4 (C s + 1) s.q
                                             have qq177 := @RankCircuits.Cash.Proof.ajs ℝ qq4 qq115 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                             have qq178 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 (C s)) (@RankCircuits.Cash.Proof.normOne ℝ qq4) qq177
                                             have qq179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq13) rfl
                                             have qq180 := RankCircuits.Cash.Proof.preL (C s) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq13)
                                             have qq181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq180 rfl
                                             let qq182 := RankCircuits.Cash.Proof.pre (C s) 1 qq13
                                             have qq183 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq13) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq182)
                                             have qq184 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq179 qq181 qq183
                                             have qq185 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq178 (@RankCircuits.Cash.Proof.normAtom ℝ qq4 (s.q⁻¹)) qq184
                                             have qq186 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq5) rfl
                                             have qq187 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 2) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 s.q) qq186
                                             have qq188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 1 qq65) rfl
                                             have qq189 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq187 qq64 qq188
                                             have qq190 := RankCircuits.Cash.Proof.preL (Nat.cast l) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq72)
                                             have qq191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 1 qq190) rfl
                                             have qq192 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq189 (@RankCircuits.Cash.Proof.normAtom ℝ qq4 s.a) qq191
                                             let qq193 := RankCircuits.Cash.Proof.pre (Nat.cast l) 1 qq72
                                             have qq194 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 (RankCircuits.Cash.Proof.pre s.q 1 qq193) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                             have qq195 := RankCircuits.Cash.Proof.normNeg _ _ _ qq192 qq194
                                             have qq196 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans qq176 qq185) qq195 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                               (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                             have qq198 := RankCircuits.Cash.Proof.preB s.q _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq193)
                                             have qq199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) qq198 rfl
                                             let qq200 := RankCircuits.Cash.Proof.pre s.q 2 qq193
                                             let qq201 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq200
                                             let qq202 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq17
                                             have qq203 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq199 qq15 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq201 qq202)
                                             have qq204 := @RankCircuits.Cash.Proof.preL ℝ _ s.q RankCircuits.Cash.Proof.eps qq182 qq182 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq182)
                                             have qq205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq204 (@Eq.refl Bool true)
                                             let qq206 := RankCircuits.Cash.Proof.pre s.q 1 qq182
                                             let qq207 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq206
                                             let qq208 := RankCircuits.Cash.Proof.node qq201 qq202
                                             have qq209 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq205 qq203 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq207 qq208)
                                             let qq211 := RankCircuits.Cash.Proof.node qq207 qq37
                                             have qq212 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq37 qq207) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq167 qq211)
                                             let qq213 := RankCircuits.Cash.Proof.node qq167 qq211
                                             have qq214 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq212 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq213 qq172)
                                             have qq215 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq208 (RankCircuits.Cash.Proof.node qq213 qq172)
                                             have qq216 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq214 qq215
                                             have qq218 := RankCircuits.Cash.Proof.preR (C s) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq13)
                                             have qq219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 1 qq218) (@Eq.refl Bool true)
                                             have qq220 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq36 qq219 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq39 qq207)
                                             have qq221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq75) rfl
                                             have qq222 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq34 qq221 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq37 qq81)
                                             have qq223 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq211 (RankCircuits.Cash.Proof.node qq39 qq81)
                                             have qq224 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq37 qq207) (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq81 qq39) qq223
                                             have qq225 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq222 qq220 qq224
                                             have qq226 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left qq23 qq32) qq225
                                             have qq227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq206) (@Eq.refl Bool true)
                                             have qq228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq33) rfl
                                             let qq229 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq206
                                             have qq230 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq227 qq228 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq229 qq153)
                                             have qq231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq38) (@Eq.refl Bool true)
                                             have qq232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq75) rfl
                                             let qq233 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq38
                                             have qq234 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq231 qq232 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq233 qq115)
                                             let qq235 := RankCircuits.Cash.Proof.node qq229 qq153
                                             have qq236 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq235 (RankCircuits.Cash.Proof.node qq233 qq115)
                                             have qq237 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq230 qq234 qq236
                                             let qq238 := RankCircuits.Cash.Proof.pre s.q 2 (RankCircuits.Cash.Proof.pre (Nat.cast l) 1 RankCircuits.Cash.Proof.eps)
                                             have qq239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq238) rfl
                                             have qq240 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 2 qq190) rfl
                                             let qq241 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq238
                                             let qq242 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq200
                                             have qq243 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq239 qq240 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq241 qq242)
                                             have qq244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq47) rfl
                                             have qq245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) qq95 rfl
                                             have qq246 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq244 qq245 (@RankCircuits.Cash.Proof.aj ℝ _ qq48 _)
                                             let qq247 := RankCircuits.Cash.Proof.node qq242 qq241
                                             let qq248 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq105
                                             let qq249 := RankCircuits.Cash.Proof.node qq48 qq248
                                             have qq250 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq243 qq246 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq247 qq249)
                                             have qq251 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq110 rfl
                                             have qq252 := RankCircuits.Cash.Proof.preL (Nat.cast l) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq75)
                                             have qq253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 2 qq252) rfl
                                             let qq254 := RankCircuits.Cash.Proof.pre s.q 2 (RankCircuits.Cash.Proof.pre (Nat.cast l) 1 qq75)
                                             let qq255 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq254
                                             have qq256 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq253 qq251 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq255 qq162)
                                             have qq257 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq250 qq256 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                             have qq258 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq70 qq85 qq257
                                             let qq259 := RankCircuits.Cash.Proof.node qq233 qq255
                                             have qq260 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq4 qq233 qq255) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq259 qq115)
                                             let qq261 := RankCircuits.Cash.Proof.node qq162 qq235
                                             let qq262 := RankCircuits.Cash.Proof.node qq259 qq115
                                             have qq263 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq235 qq162) qq260 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq261 qq262)
                                             let qq264 := RankCircuits.Cash.Proof.node qq247 qq249
                                             have qq265 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq264 (RankCircuits.Cash.Proof.node qq261 qq262)
                                             have qq266 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq263 qq265
                                             have qq267 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ qq226 qq237) qq258 qq266
                                             have qq268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 2 qq143) rfl
                                             have qq269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 2 qq252) rfl
                                             let qq270 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq145
                                             let qq271 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq254
                                             have qq272 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq268 qq269 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq270 qq271)
                                             have qq273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq56 rfl
                                             have qq274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq110 rfl
                                             have qq275 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq273 qq274 (@RankCircuits.Cash.Proof.ajs ℝ _ _ qq114)
                                             let qq276 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq147
                                             let qq277 := RankCircuits.Cash.Proof.node qq114 qq270
                                             have qq278 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq277 (RankCircuits.Cash.Proof.node qq271 qq276)
                                             have qq279 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq270 qq114) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq271 qq276) qq278
                                             have qq280 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq272 qq275 qq279
                                             have qq281 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq70 qq155 qq280
                                             have qq282 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq113 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq283 := @RankCircuits.Cash.Proof.right0 ℝ _ qq114 qq270 qq162 RankCircuits.Cash.Proof.z qq270 qq282 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq270)
                                             let qq284 := RankCircuits.Cash.Proof.node qq270 qq235
                                             have qq285 := @RankCircuits.Cash.Proof.left0 ℝ _ qq162 qq235 qq277 qq270 qq284 qq283 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq270 qq235)
                                             have qq286 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq254 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have qq287 := @RankCircuits.Cash.Proof.left1 ℝ _ qq233 qq255 qq271 RankCircuits.Cash.Proof.z qq233 qq286 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq233)
                                             let qq288 := RankCircuits.Cash.Proof.node qq115 qq276
                                             have qq289 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq287 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq115 qq276) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq233 qq288)
                                             let qq290 := RankCircuits.Cash.Proof.node qq233 qq288
                                             have qq291 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq285 qq289 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq284 qq290)
                                             have qq292 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq264 (RankCircuits.Cash.Proof.node qq284 qq290)
                                             have qq293 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq291 qq292
                                             have qq294 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq267 qq281 qq293
                                             have qq295 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq145 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq296 := @RankCircuits.Cash.Proof.left1 ℝ _ qq162 qq146 qq270 RankCircuits.Cash.Proof.z qq162 qq295 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq162)
                                             have qq297 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq206 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq298 := @RankCircuits.Cash.Proof.both ℝ _ qq207 qq37 qq229 qq153 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq297 qq151 qq25
                                             have qq299 := @RankCircuits.Cash.Proof.both ℝ _ qq167 qq211 qq270 qq235 qq162 RankCircuits.Cash.Proof.z qq162 qq296 qq298 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq162)
                                             have qq300 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq147 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq301 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq137 qq300 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq148)
                                             let qq302 := RankCircuits.Cash.Proof.node qq233 qq148
                                             have qq303 := @RankCircuits.Cash.Proof.right1 ℝ _ qq233 qq288 qq172 qq148 qq302 qq301 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq233 qq148)
                                             have qq304 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq299 qq303 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq162 qq302)
                                             have qq305 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq200 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                             have qq306 := @RankCircuits.Cash.Proof.right0 ℝ _ qq242 qq241 qq201 RankCircuits.Cash.Proof.z qq241 qq305 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq241)
                                             let qq307 := RankCircuits.Cash.Proof.node qq248 qq202
                                             have qq308 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq202 qq248) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq48 qq307)
                                             let qq309 := RankCircuits.Cash.Proof.node qq48 qq307
                                             have qq310 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq306 qq308 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq241 qq309)
                                             have qq311 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq241 qq309) (RankCircuits.Cash.Proof.node qq162 qq302)
                                             have qq312 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq310 qq304 qq311
                                             have qq314 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq238 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq315 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have qq316 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq105 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                             have qq317 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have qq318 := @RankCircuits.Cash.Proof.both ℝ _ qq106 qq123 qq248 qq202 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq316 qq317 qq25
                                             have qq319 := @RankCircuits.Cash.Proof.both ℝ _ qq104 qq124 qq48 qq307 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq315 qq318 qq25
                                             have qq320 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf
                                               ⟨1, 0, 0⟩ qq238) qq127 qq241 qq309 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq314 qq319 qq25
                                             have qq321 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq113 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have qq322 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq321 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq153)
                                             have qq323 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq147 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq324 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq323 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq233)
                                             let qq325 := RankCircuits.Cash.Proof.node qq153 qq233
                                             have qq326 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node qq114 qq153) qq276 qq162 qq302 qq153 qq233 qq325 qq322 qq324 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq153 qq233)
                                             have qq327 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq320 qq326 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq325)
                                             have qq329 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have qq330 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq151 qq329 qq25
                                             have qq332 := fun (qq1 : ¬(C s + 1) / s.q ≤ 2 * s.q * Nat.cast l * s.a) => have qq197 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq196
                                               (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq210 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq29 qq197 qq209 :);
                                               have qq217 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq175 qq210 qq216 :);
                                               have qq313 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq217 qq294 qq312 :);
                                               have qq328 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq141 qq313 qq327 :);
                                               have qq331 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq41 qq328 qq330 :); (RankCircuits.Cash.Proof.hfalse qq331 :)
                                             exact Classical.byContradiction qq332)
  (set_option backward.isDefEq.respectTransparency false in
   have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
   let qq3 := 20 * s.q * Nat.cast l * s.a
   let qq4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let qq5 := RankCircuits.Cash.Proof.pre s.q 1 RankCircuits.Cash.Proof.eps
   have qq6 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq5) rfl
   have qq7 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 2) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 s.q) qq6
   have qq8 := @RankCircuits.Cash.Proof.normAtom ℝ qq4 (Nat.cast l)
   have qq9 := @RankCircuits.Cash.Proof.epsL ℝ qq4 (RankCircuits.Cash.Proof.pre (Nat.cast l) 1 RankCircuits.Cash.Proof.eps)
   have qq10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 1 qq9) rfl
   have qq11 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq7 qq8 qq10
   have qq12 := @RankCircuits.Cash.Proof.epsL ℝ qq4 (RankCircuits.Cash.Proof.pre s.a 1 RankCircuits.Cash.Proof.eps)
   have qq13 := RankCircuits.Cash.Proof.preL (Nat.cast l) _ _ _ 1 qq12
   have qq14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 1 qq13) rfl
   have qq15 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq11 (@RankCircuits.Cash.Proof.normAtom ℝ qq4 s.a) qq14
   have qq16 := @RankCircuits.Cash.Rules.div_rule ℝ qq4 (C s + 1) s.q
   let qq17 := s.q⁻¹
   let qq18 := RankCircuits.Cash.Proof.pre qq17 1 RankCircuits.Cash.Proof.eps
   have qq19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq18) rfl
   have qq20 := RankCircuits.Cash.Proof.preL (C s) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq18)
   have qq21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq20 rfl
   let qq22 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq18
   let qq23 := RankCircuits.Cash.Proof.pre (C s) 1 qq18
   let qq24 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq23
   have qq25 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq19 qq21 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq22 qq24)
   have qq26 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normOne ℝ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))
     (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq17) qq25
   have qq27 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq28 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq29 := @RankCircuits.Cash.Proof.azl ℝ qq4 RankCircuits.Cash.Proof.z
   have qq30 := @RankCircuits.Cash.Proof.both ℝ _ qq24 qq22 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq23) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ qq18) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq27 qq28 qq29
   have qq31 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans qq16 qq26) qq30
   have qq32 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq15 qq31 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have qq33 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq32 ex
   have qq34 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have qq35 := @RankCircuits.Cash.Proof.epsL ℝ qq4 RankCircuits.Cash.Proof.eps
   have qq36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) qq35 rfl
   have qq37 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 10) qq36
   have qq38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) qq35 rfl
   have qq39 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq4) qq37 qq38
   have qq40 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq4 1 10) qq39
   have qq41 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq42 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 s.q) qq41
   let qq43 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq5
   have qq44 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 9⟩ RankCircuits.Cash.Proof.eps) qq43
   have qq45 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq40 qq42 qq44
   have qq46 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq45 ql
   have qq47 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨60, 0, 0⟩) rfl
   have qq48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨60, 0, 0⟩) (⟨6, 0, 0⟩) qq35 rfl
   have qq49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨60, 0, 0⟩) (⟨0, 60, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq5) rfl
   let qq50 := RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ qq5
   have qq51 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq50
   have qq52 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq48 qq49 qq51
   have qq53 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq46 qq47 qq52
   have qq55 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq4) qq29
   have qq56 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq17) qq55 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq22)
   have qq58 := fun (qq54 : 0 < qq17) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq56 qq54
   have qq60 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq4) qq42 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq43)
   have qq62 := fun (qq59 : s.q ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq60 qq59
   have qq63 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ qq4 s.q)
   have qq65 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq4) qq29
   have qq66 := @RankCircuits.Cash.Proof.azr ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq5)
   have qq67 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 s.q) qq65 qq66
   have qq68 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq67 q
   have qq69 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq71 := fun (qq64 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge qq43) => have qq70 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq64 qq68 qq69 :); (RankCircuits.Cash.Proof.hfalse qq70 :)
   have qq72 := Or.resolve_right (Or.imp qq58 qq62 (And.left (And.right qq63))) qq71
   let qq73 := RankCircuits.Cash.Proof.pre (D s) 1 RankCircuits.Cash.Proof.eps
   have qq74 := @RankCircuits.Cash.Proof.azr ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq73)
   have qq75 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 (D s)) qq65 qq74
   have qq76 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq75 dp
   have qq77 := RankCircuits.Cash.Proof.preL qq17 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq73)
   have qq78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq77 rfl
   have qq79 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq72 qq76 qq78
   have qq80 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨3, 0, 4⟩) rfl
   let qq81 := RankCircuits.Cash.Proof.pre qq17 1 qq73
   have qq82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 4⟩) (⟨3, 0, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq81) (@Eq.refl Bool true)
   have qq83 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq79 qq80 qq82
   have qq84 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq53 qq83 (@RankCircuits.Cash.Proof.left0 ℝ _ _ qq50 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ qq50))
   have qq87 := fun (qq85 : s.q = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq60 qq85
   have qq89 := RankCircuits.Cash.Proof.preL s.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq18)
   have qq90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq89 rfl
   have qq91 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 s.q) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq17) qq90
   let qq92 := RankCircuits.Cash.Proof.pre s.q 1 qq18
   have qq93 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq94 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq4) (RankCircuits.Cash.Proof.normNeg _ _ _ qq91 qq93) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq96 := fun (qq88 : s.q * qq17 = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq94 qq88
   have qq97 := Or.imp qq87 qq96 (And.right (And.right (And.right qq63)))
   have qq100 := fun (qq98 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq qq43) => have qq99 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq98 qq68 qq69 :); (RankCircuits.Cash.Proof.hfalse qq99 :)
   have qq101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 6, 0⟩) (⟨0, 6, 0⟩) qq35 rfl
   have qq102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq92) (@Eq.refl Bool true)
   let qq103 := RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ qq92
   have qq104 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ RankCircuits.Cash.Proof.eps) qq103
   have qq105 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq101 qq102 qq104
   have qq106 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left qq97 qq100) qq105
   have qq107 := @RankCircuits.Cash.Proof.normAtom ℝ qq4 (Nat.cast n)
   have qq108 := @RankCircuits.Cash.Proof.epsL ℝ qq4 (RankCircuits.Cash.Proof.pre (U s) 1 RankCircuits.Cash.Proof.eps)
   have qq109 := RankCircuits.Cash.Proof.preL (Nat.cast n) _ _ _ 1 qq108
   have qq110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq109 rfl
   have qq111 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq107 (@RankCircuits.Cash.Proof.normAtom ℝ qq4 (U s)) qq110
   let qq112 := RankCircuits.Cash.Proof.pre (Nat.cast n) 1 (RankCircuits.Cash.Proof.pre (U s) 1 RankCircuits.Cash.Proof.eps)
   have qq113 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq112 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq114 := RankCircuits.Cash.Proof.normNeg _ _ _ qq111 qq113
   have qq115 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq15 qq114 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have qq116 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq115 u
   have qq117 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨1, 0, 4⟩) rfl
   have qq118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq112) rfl
   let qq119 := RankCircuits.Cash.Proof.pre (Nat.cast l) 1 (RankCircuits.Cash.Proof.pre s.a 1 RankCircuits.Cash.Proof.eps)
   let qq120 := RankCircuits.Cash.Proof.pre s.q 1 qq119
   have qq121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 4⟩) (⟨2, 0, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq120) (@Eq.refl Bool true)
   let qq122 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 4⟩ qq112
   let qq123 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 4⟩ qq120
   have qq124 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq118 qq121 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq122 qq123)
   have qq125 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq116 qq117 qq124
   have qq126 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq106 qq125 (@RankCircuits.Cash.Proof.right0 ℝ _ qq122 qq123 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ qq103 qq122 _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ qq103 qq122) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq123))
   have qq127 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 RankCircuits.Cash.Proof.eps (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
   let qq128 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 4⟩ qq81
   have qq129 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq127 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq128)
   let qq130 := RankCircuits.Cash.Proof.node qq103 qq122
   have qq131 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq129 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq128 qq130)
   have qq132 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq128 qq130) (RankCircuits.Cash.Proof.node qq123 qq50)
   have qq133 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq131 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq50 qq123) qq132
   have qq134 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq84 qq126 qq133
   have qq135 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq136 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 (D s)) qq135
   have qq137 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (C s) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq73)
   have qq138 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 (C s)) qq136 qq137
   have qq139 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq138 d
   have qq140 := RankCircuits.Cash.Proof.preR (C s) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq18)
   have qq141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq140 rfl
   have qq142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq77 rfl
   have qq143 := @RankCircuits.Cash.Proof.ajs ℝ qq4 qq24 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq81)
   have qq144 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq141 qq142 qq143
   have qq145 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq72 qq139 qq144
   have qq146 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨4, 0, 4⟩) rfl
   have qq147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 4⟩) (⟨0, 4, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq81) rfl
   have qq148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 4⟩) (⟨4, 0, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq23) (@Eq.refl Bool true)
   let qq149 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 4⟩ qq23
   have qq150 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 4⟩ qq81) qq149
   have qq151 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq147 qq148 qq150
   have qq152 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq145 qq146 qq151
   have qq153 := @RankCircuits.Cash.Rules.div_rule ℝ qq4 (D s + 1) s.q
   have qq154 := RankCircuits.Cash.Proof.preR qq17 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq73)
   have qq155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq154 rfl
   let qq156 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq81
   have qq157 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq19 qq155 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq22 qq156)
   have qq158 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 (D s)) (@RankCircuits.Cash.Proof.normOne ℝ qq4) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _))
     (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq17) qq157
   have qq159 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq111 (Eq.trans qq16 qq26) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let qq160 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq112
   have qq161 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq18 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq162 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq18
   have qq163 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq161 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq24 qq162)
   let qq164 := RankCircuits.Cash.Proof.node qq156 qq160
   have qq165 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq164 (RankCircuits.Cash.Proof.node qq24 qq162)
   have qq166 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq160 qq156) qq163 qq165
   have qq167 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq159 (Eq.trans qq153 qq158) qq166
   have qq168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 1 qq13) rfl
   have qq169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq5) rfl
   have qq170 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 8) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 s.q) qq169
   have qq171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 1 qq9) rfl
   have qq172 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq170 qq8 qq171
   have qq173 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq172 (@RankCircuits.Cash.Proof.normAtom ℝ qq4 s.a) qq168
   have qq174 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ qq167 qq173 (@RankCircuits.Cash.Proof.left1 ℝ _ qq164 _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ qq24 qq162 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ qq24 _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ qq162)) (@RankCircuits.Cash.Proof.aj ℝ _ qq164 _))
   have qq175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 1 qq13) rfl
   have qq176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq5) rfl
   have qq177 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 20) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 s.q) qq176
   have qq178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (RankCircuits.Cash.Proof.preL s.q _ _ _ 1 qq9) rfl
   have qq179 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq177 qq8 qq178
   have qq180 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq179 (@RankCircuits.Cash.Proof.normAtom ℝ qq4 s.a) qq175
   have qq181 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq120 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
   have qq182 := @RankCircuits.Cash.Proof.normNeg ℝ _ qq3 (RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ qq120) (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ qq120) qq180 qq181
   have qq183 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq120 (⟨8, 0, 0⟩) (⟨0, 20, 0⟩) (⟨0, 12, 0⟩) rfl
   let qq184 := RankCircuits.Cash.Proof.leaf ⟨0, 12, 0⟩ qq120
   have qq185 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq183 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq184 qq24)
   let qq186 := RankCircuits.Cash.Proof.node qq184 qq24
   have qq187 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq185 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq186 qq162)
   let qq188 := RankCircuits.Cash.Proof.node qq186 qq162
   have qq189 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq187 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq164 qq188)
   have qq190 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq174 qq182 qq189
   have qq192 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq81) (@Eq.refl Bool true)
   have qq193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq112) rfl
   have qq194 := @RankCircuits.Cash.Proof.mulR ℝ _ qq156 qq160 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq156 qq160 qq164 qq192 qq193 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq156 qq160)
   have qq195 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 12, 0⟩) (⟨0, 12, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq120) (@Eq.refl Bool true)
   have qq196 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq23) (@Eq.refl Bool true)
   have qq197 := @RankCircuits.Cash.Proof.mulR ℝ _ qq184 qq24 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq184 qq24 qq186 qq195 qq196 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq184 qq24)
   have qq198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq18) rfl
   have qq199 := @RankCircuits.Cash.Proof.mulR ℝ _ qq186 qq162 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq186 qq162 qq188 qq197 qq198 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq186 qq162)
   have qq200 := @RankCircuits.Cash.Proof.mulR ℝ _ qq164 qq188 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq164 qq188 (RankCircuits.Cash.Proof.node qq164 qq188) qq194 qq199
     (@RankCircuits.Cash.Proof.aj ℝ qq4 qq164 qq188)
   have qq201 := RankCircuits.Cash.Proof.preB s.q _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq119)
   have qq202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨0, 12, 0⟩) (⟨120, 0, 0⟩) qq201 rfl
   have qq203 := RankCircuits.Cash.Proof.preL s.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq23)
   have qq204 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) qq203 (@Eq.refl Bool true)
   let qq205 := RankCircuits.Cash.Proof.pre s.q 2 qq119
   let qq206 := RankCircuits.Cash.Proof.leaf ⟨120, 0, 0⟩ qq205
   let qq207 := RankCircuits.Cash.Proof.pre s.q 1 qq23
   let qq208 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq207
   have qq209 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq202 qq204 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq206 qq208)
   have qq210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨2, 0, 0⟩) (⟨0, 20, 0⟩) qq89 rfl
   let qq211 := RankCircuits.Cash.Proof.node qq206 qq208
   let qq212 := RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ qq92
   have qq213 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq209 qq210 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq211 qq212)
   have qq214 := RankCircuits.Cash.Proof.preL s.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq81)
   have qq215 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) qq214 (@Eq.refl Bool true)
   have qq216 := RankCircuits.Cash.Proof.preL s.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq112)
   have qq217 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) qq216 rfl
   let qq218 := RankCircuits.Cash.Proof.pre s.q 1 qq81
   let qq219 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq218
   let qq220 := RankCircuits.Cash.Proof.pre s.q 1 qq112
   let qq221 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq220
   have qq222 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq215 qq217 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq219 qq221)
   have qq223 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.node qq221 qq219) (RankCircuits.Cash.Proof.node qq211 qq212)
   have qq224 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq222 qq213 qq223
   let qq225 := RankCircuits.Cash.Proof.node qq206 qq156
   have qq226 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq156 qq206) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq225 qq208)
   let qq227 := RankCircuits.Cash.Proof.node qq225 qq208
   let qq228 := RankCircuits.Cash.Proof.node qq212 qq160
   have qq229 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq226 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq160 qq212) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq227 qq228)
   let qq230 := RankCircuits.Cash.Proof.node qq24 qq221
   have qq231 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq4 qq24 qq221) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq184 qq230)
   let qq232 := RankCircuits.Cash.Proof.node qq184 qq230
   let qq233 := RankCircuits.Cash.Proof.node qq162 qq219
   have qq234 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq231 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq162 qq219) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq232 qq233)
   have qq235 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq227 qq228) (RankCircuits.Cash.Proof.node qq232 qq233)
   have qq236 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq229 qq234 qq235
   have qq237 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq200 qq224 qq236
   have qq238 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨10, 0, 0⟩) rfl
   have qq239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) qq35 rfl
   have qq240 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq5) rfl
   have qq241 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq5)
   have qq242 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq239 qq240 qq241
   have qq243 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq46 qq238 qq242
   have qq245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 4⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq207) (@Eq.refl Bool true)
   have qq246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨120, 0, 0⟩) (⟨1, 0, 4⟩) (⟨24, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq205) (@Eq.refl Bool true)
   have qq247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq81) rfl
   let qq248 := RankCircuits.Cash.Proof.leaf ⟨24, 0, 0⟩ qq205
   let qq249 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 4⟩ qq81
   have qq250 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq246 qq247 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq248 qq249)
   let qq251 := RankCircuits.Cash.Proof.node qq248 qq249
   let qq252 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq207
   have qq253 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq250 qq245 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq251 qq252)
   have qq254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 20, 0⟩) (⟨1, 0, 4⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq92) rfl
   have qq255 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq112) rfl
   let qq256 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ qq92
   let qq257 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 4⟩ qq112
   have qq258 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq254 qq255 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq256 qq257)
   let qq259 := RankCircuits.Cash.Proof.node qq256 qq257
   have qq260 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq251 qq252) qq259
   have qq261 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq253 qq258 qq260
   have qq262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 12, 0⟩) (⟨1, 0, 4⟩) (⟨0, 12, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq120) rfl
   have qq263 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq23) rfl
   have qq264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 4⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq220) (@Eq.refl Bool true)
   let qq265 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 4⟩ qq23
   let qq266 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq220
   have qq267 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq263 qq264 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq265 qq266)
   let qq268 := RankCircuits.Cash.Proof.leaf ⟨0, 12, 4⟩ qq120
   let qq269 := RankCircuits.Cash.Proof.node qq265 qq266
   have qq270 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq262 qq267 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq268 qq269)
   have qq271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 4⟩) (⟨2, 0, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq18) rfl
   have qq272 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 4⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq218) (@Eq.refl Bool true)
   let qq273 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 4⟩ qq18
   let qq274 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq218
   have qq275 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq271 qq272 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq273 qq274)
   let qq276 := RankCircuits.Cash.Proof.node qq273 qq274
   have qq277 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq268 qq269) qq276
   have qq278 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq270 qq275 qq277
   have qq279 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq261 qq278 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq281 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq81 (⟨0, 4, 4⟩) (⟨1, 0, 4⟩) (⟨0, 3, 4⟩) rfl
   let qq282 := RankCircuits.Cash.Proof.leaf ⟨0, 3, 4⟩ qq81
   have qq283 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq281 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq248 qq282)
   let qq284 := RankCircuits.Cash.Proof.node qq248 qq282
   have qq285 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq283 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq284 qq252)
   have qq286 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq284 qq252) qq259
   have qq287 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq285 qq286
   have qq288 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq23 (⟨4, 0, 4⟩) (⟨1, 0, 4⟩) (⟨1, 0, 0⟩) rfl
   let qq289 := RankCircuits.Cash.Proof.node qq24 qq266
   have qq290 := @RankCircuits.Cash.Proof.right0 ℝ _ qq265 qq266 qq149 qq24 qq289 qq288 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq24 qq266)
   have qq291 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq290 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq268 qq289)
   have qq292 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq268 qq289) qq276
   have qq293 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq291 qq292
   have qq294 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq287 qq293 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) qq89 rfl
   have qq297 := @RankCircuits.Cash.Proof.ajs ℝ qq4 qq22 (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ qq92)
   have qq298 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq19 qq296 qq297
   have qq299 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq243 qq72 qq298
   have qq300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨3, 0, 4⟩) (⟨0, 6, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq92) rfl
   have qq301 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 4⟩) (⟨3, 0, 4⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq18) rfl
   let qq302 := RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ qq92
   let qq303 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 4⟩ qq18
   have qq304 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq300 qq301 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq302 qq303)
   have qq305 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq299 qq80 qq304
   have qq306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨60, 0, 0⟩) (⟨60, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq5) rfl
   have qq307 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq68 qq47 qq306
   have qq308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq214 rfl
   have qq309 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq216 rfl
   let qq310 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq218
   let qq311 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq220
   have qq312 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq308 qq309 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq310 qq311)
   have qq313 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) qq89 rfl
   have qq314 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 12, 0⟩) (⟨0, 12, 0⟩) qq201 rfl
   have qq315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq203 rfl
   let qq316 := RankCircuits.Cash.Proof.leaf ⟨0, 12, 0⟩ qq205
   let qq317 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq207
   have qq318 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq314 qq315 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq316 qq317)
   let qq319 := RankCircuits.Cash.Proof.node qq316 qq317
   let qq320 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq92
   have qq321 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq318 qq313 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq319 qq320)
   have qq322 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.node qq311 qq310) (RankCircuits.Cash.Proof.node qq319 qq320)
   have qq323 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq312 qq321 qq322
   have qq325 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨2, 0, 0⟩) rfl
   have qq326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq92) rfl
   have qq327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 12, 0⟩) (⟨2, 0, 0⟩) (⟨0, 24, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq205) rfl
   have qq328 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq207) rfl
   let qq329 := RankCircuits.Cash.Proof.leaf ⟨0, 24, 0⟩ qq205
   let qq330 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq207
   have qq331 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq327 qq328 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq329 qq330)
   let qq332 := RankCircuits.Cash.Proof.node qq329 qq330
   let qq333 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ qq92
   have qq334 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq331 qq326 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq332 qq333)
   have qq335 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq220) rfl
   have qq336 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq218) rfl
   let qq337 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq220
   let qq338 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ qq218
   have qq339 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq335 qq336 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq337 qq338)
   have qq340 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq332 qq333) (RankCircuits.Cash.Proof.node qq337 qq338)
   have qq341 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq334 qq339 qq340
   have qq344 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq92 (⟨0, 6, 0⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   let qq345 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq92
   have qq346 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq344 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq332 qq345)
   let qq347 := RankCircuits.Cash.Proof.leaf ⟨60, 0, 0⟩ qq5
   let qq348 := RankCircuits.Cash.Proof.node qq347 qq338
   let qq349 := RankCircuits.Cash.Proof.node qq303 qq348
   have qq350 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq4 qq303 qq348) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq337 qq349)
   have qq351 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq332 qq345) (RankCircuits.Cash.Proof.node qq337 qq349)
   have qq352 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq346 qq350 qq351
   have qq354 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq205 (⟨24, 0, 0⟩) (⟨0, 24, 0⟩) rfl
   have qq355 := @RankCircuits.Cash.Proof.left0 ℝ _ qq248 qq282 qq329 RankCircuits.Cash.Proof.z qq282 qq354 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq282)
   have qq356 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq207 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq357 := @RankCircuits.Cash.Proof.both ℝ _ qq284 qq252 qq329 qq330 qq282 RankCircuits.Cash.Proof.z qq282 qq355 qq356 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq282)
   have qq358 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq92 (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) (⟨0, 6, 0⟩) rfl
   let qq359 := RankCircuits.Cash.Proof.node qq302 qq257
   have qq360 := @RankCircuits.Cash.Proof.left0 ℝ _ qq256 qq257 qq345 qq302 qq359 qq358 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq302 qq257)
   have qq361 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq357 qq360 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq282 qq359)
   have qq362 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq220 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq363 := @RankCircuits.Cash.Proof.left1 ℝ _ qq24 qq266 qq337 RankCircuits.Cash.Proof.z qq24 qq362 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq24)
   let qq364 := RankCircuits.Cash.Proof.node qq268 qq24
   have qq365 := @RankCircuits.Cash.Proof.left1 ℝ _ qq268 qq289 qq337 qq24 qq364 qq363 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq268 qq24)
   have qq366 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq18 (⟨2, 0, 4⟩) (⟨3, 0, 4⟩) (⟨1, 0, 0⟩) rfl
   have qq367 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq218 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq368 := @RankCircuits.Cash.Proof.right1 ℝ _ qq347 qq338 qq274 RankCircuits.Cash.Proof.z qq347 qq367 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq347)
   let qq369 := RankCircuits.Cash.Proof.node qq22 qq347
   have qq370 := @RankCircuits.Cash.Proof.both ℝ _ qq273 qq274 qq303 qq348 qq22 qq347 qq369 qq366 qq368 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq22 qq347)
   have qq371 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq365 qq370 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq364 qq369)
   have qq372 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq361 qq371 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have qq374 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq81 (⟨3, 0, 4⟩) (⟨0, 3, 4⟩) rfl
   have qq375 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq92 (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
   have qq376 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq112 (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) rfl
   have qq377 := @RankCircuits.Cash.Proof.both ℝ _ qq103 qq122 qq302 qq257 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq375 qq376 qq29
   have qq378 := @RankCircuits.Cash.Proof.both ℝ _ qq128 qq130 qq282 qq359 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq374 qq377 qq29
   have qq379 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq5 (⟨0, 60, 0⟩) (⟨60, 0, 0⟩) rfl
   have qq380 := @RankCircuits.Cash.Proof.right1 ℝ _ qq22 qq347 qq50 RankCircuits.Cash.Proof.z qq22 qq379 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq22)
   have qq381 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq120 (⟨2, 0, 4⟩) (⟨0, 12, 4⟩) (⟨0, 2, 0⟩) rfl
   let qq382 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ qq120
   have qq383 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq381 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq382 qq24)
   let qq384 := RankCircuits.Cash.Proof.node qq382 qq24
   have qq385 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq383 qq380 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq384 qq22)
   have qq386 := @RankCircuits.Cash.Proof.azl ℝ qq4 (RankCircuits.Cash.Proof.node qq384 qq22)
   have qq387 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq378 qq385 qq386
   have qq390 := fun (qq1 : ¬Nat.cast n * U s + (C s + 1) / s.q + (D s + 1) / s.q + loss s ≤ qq3) => have qq191 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq190
     (@RankCircuits.Cash.Proof.negLE ℝ _ _ qq3 qq1) :); have qq244 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq243 qq191 qq237 :);
     have qq280 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq244 qq117 qq279 :);
     have qq295 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq152 qq280 qq294 :); have qq324 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq68 qq191 qq323 :);
     have qq342 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq324 qq325 qq341 :); have qq343 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq307 qq342
     (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ qq337 qq338 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ qq338) (@RankCircuits.Cash.Proof.aj ℝ _ qq337 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have qq353 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq305 qq343 qq352 :);
     have qq373 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq295 qq353 qq372 :);
     have qq388 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq134 qq373 qq387 :); have qq389 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq33 qq388
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ qq384 qq22 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ qq382 qq24 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq120 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq23 _ _
     (@Eq.refl Bool true)) qq29) (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq18 _ _ (@Eq.refl Bool true)) qq29) :); (RankCircuits.Cash.Proof.hfalse qq389 :)
   exact Classical.byContradiction qq390)

/-- Means including boundary data. -/
def cumulus (A : I → ℝ) : Patch.World I l m n → ℝ :=
  Sum.elim A (Sum.elim (fun _ => s.C) (Sum.elim (fun _ => s.D) (fun _ => s.U)))

end Sky

theorem iid_enlarge {I J : Type} [Fintype I] [Fintype J]
    (A : I → ℝ) (B : J → ℝ) {f : State I → ℝ} {a : ℝ}
    (h : (iid A).Mean f a) :
    (iid (Sum.elim A B)).Mean (fun z => f (z ∘ Sum.inl)) a := by
  apply pull (Equiv.sumArrowEquivProdArrow I J ℕ) _ (h.fst (iid B))
  intro z
  simp only [iid,Die.pi,Die.pair,Fintype.prod_sum_type]
  rfl

namespace Patch

variable [Fintype I] (P : Patch I l m n)

/-- Expected maximum marks nearly full X mean. Integrate `gather`:
deficit controlled by `mean_fee`, using preservation for exit variables. -/
theorem storm {A : I → ℝ} (h : ∀ i, 0 ≤ A i) (s : Sky l m n)
    (hx : ∀ i j, A (P.x i j) = s.a)
    (hy : ∀ i k, A (P.y i k) = s.b)
    {p : ℝ} (hp : (iid A).Mean (fun z => (P.win z:ℝ)) p) :
    (1-20*s.q) * l * n * s.a ≤ p := by
  let B := s.cumulus A
  obtain ⟨cp,dp,up,dr,ur⟩ := s.rates
  have nn : ∀ i, 0 ≤ B i := by
    rintro (_|(_|(_|_)))
    · exact h _
    · exact cp.le
    · exact dp.le
    · exact up.le
  have stable : Stable B P.season := by
    unfold season middle
    change Stable B (P.last.flow .drain ∘ P.first.flow .rain)
    refine Stable.comp (A := B) (f := P.last.flow .drain) (g := P.first.flow .rain)
      (P.last.stable .drain ?_) (P.first.stable .rain ?_)
    · intro i k; change ratio (A (P.x i k)) = _
      rw [hx]; exact ur
    · intro i k; change ratio s.D = _ * ratio (A (P.y i k))
      rw [hy]; exact dr
  have d : (iid B).Mean (fun z => (P.drops z - s.md)^2) (m*(s.D*(s.D+1))) := by
    have t := iid_second nn P.first.ih
    have e (j) : B (P.first.h j) = s.D := rfl
    simpa [e,drops,Sky.md] using t
  have u : (iid B).Mean P.drains (n*s.U) := by
    have e (j) : B (P.last.h j) = s.U := rfl
    unfold drains
    simpa [e] using iid_first nn P.last.h
  have c : (iid B).Mean (fun z => (P.exit z - s.lc)^2) (l*(s.C*(s.C+1))) := by
    have t := stable.mean
      (v := fun z => ((∑ i, (z (P.last.v i):ℝ)) - ∑ i, B (P.last.v i))^2) (iid_second nn P.last.iv)
    have e (j) : B (P.last.v j) = s.C := rfl
    simpa [e,exit,Sky.lc] using t
  have w : (iid B).Mean (fun z => (P.win (z ∘ Sum.inl):ℝ)) p :=
    iid_enlarge (f := fun z => (P.win z:ℝ)) A _ hp
  have x : (iid B).Mean (fun z => ∑ i, ∑ j, (z (P.last.bulk i j):ℝ)) (l*(n*s.a)) := by
    have e i j : B (P.last.bulk i j) = s.a := hx i j
    simpa [e] using Mean.sum (fun i => iid_first nn (P.last.bulk i))
  have fee := ((u.add (c.scale s.slopeC)).add (d.scale s.slopeD)).add
    (mean_const (iid B) s.loss)
  have cmp := x.le (w.add (fee.scale n)) fun z =>
    (P.gather z).trans (by
      apply add_le_add le_rfl
      rw [mul_comm _ (n:ℝ)]
      exact mul_le_mul_of_nonneg_left
        (s.deficit _ _ _ (sum_nonneg fun _ _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  linarith only [cmp,mul_le_mul_of_nonneg_left s.mean_fee (Nat.cast_nonneg n)]

end Patch
end Burke
end OAI.NumberTheory.EllipticRank.Apex
