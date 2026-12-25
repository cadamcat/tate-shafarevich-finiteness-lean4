-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.Hop.Mix

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace Hop.Cert

variable (C : Cert A)

def grouping (A : Problem ι) : Grouping A where
  X := A.X
  Y := A.Y
  Z := A.Z
  gx := id
  gy := id
  gz := id
  E := A.edge

variable (h : ℝ)

def tint : Tint := ⟨C.q,h,C.δ,(1-C.δ)/C.δ⟩
def χ : Face ι := C.δ⁻¹ • coord none

abbrev fiber (y : A.Y) := {i // C.y i = y}
def chunk (y : A.Y) : Chunk := ⟨1,1,Nat.card (C.fiber y)⟩
def lane (y : A.Y) : (C.chunk y).Lane ≃ C.fiber y := (Finite.equivFin _).symm
def idAt {y} (j : (C.chunk y).Lane) := (C.lane y j).val

def X (i : C.I) := spot (C.K i) 0 (1-C.δ) h (C.x i)
def Y (y : A.Y) := spot (A.sy y) 0 C.δ h y
def Z (i : C.I) := spot (A.sz (C.z i)) (C.shift i h) 1 h (C.z i)

def a (i : C.I) := (1-4*C.q)*h*(C.K i).mass
def b (y : A.Y) := (1-4*C.q)*h/C.δ*(A.sy y).mass

/-- Shared scalar Y multiplying many X, one lane per matched edge
using this Y. Slots worth rates `a` (X), `b` (Y) by collar mass. -/
def facet (y : A.Y) : Facet (grouping A) where
  c := C.chunk y
  r := Sum.elim (fun p => C.a h (C.idAt p.2)) (fun _ => C.b h y)
  χ := C.χ
  x _ j := C.X h (C.idAt j)
  y _ _ := C.Y h y
  z _ j := C.Z h (C.idAt j)

namespace Works
variable {C h} (g : C.Works h)
include g

lemma tiny : 0 < C.δ ∧ C.δ ≤ C.q ∧ C.q ≤ 1/10^6 ∧ 0 < h ∧ h ≤ C.q :=
  ⟨g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le⟩

lemma pos_w : 0 < (C.tint h).w := by dsimp only [tint]; (set_option backward.isDefEq.respectTransparency false in
                                                         rename_i qi1
                                                         let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                         have q3 := @RankCircuits.Cash.Rules.div_rule ℝ q2 (1 - C.δ) C.δ
                                                         let q4 := RankCircuits.Cash.Proof.pre C.δ⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                         have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q4) rfl
                                                         have q6 := RankCircuits.Cash.Proof.preL C.δ _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q4)
                                                         have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q6 rfl
                                                         have q8 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre C.δ 1 q4))
                                                         have q9 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5 q7 q8
                                                         have q10 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ _)
                                                           (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                           (@RankCircuits.Cash.Proof.normAtom ℝ q2 (C.δ⁻¹)) q9
                                                         have q11 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q12 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                                         have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre C.δ 1 q4) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q14 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q11 q13 q12
                                                         have q15 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q3 q10) q14
                                                         have q16 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q15 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                                         have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                         have q19 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                                                         have q20 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 10)
                                                         have q21 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                                         have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q21 rfl
                                                         have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q20 q22
                                                         have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q21 rfl
                                                         have q25 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q23 (@RankCircuits.Cash.Proof.normNat ℝ q2 10) q24
                                                         have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q21 rfl
                                                         have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q25 q26
                                                         have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q21 rfl
                                                         have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q21 rfl
                                                         have q30 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) (RankCircuits.Cash.Proof.invConst _ _ _ q27 q28) q29
                                                         let q31 := RankCircuits.Cash.Proof.pre C.q 1 RankCircuits.Cash.Proof.eps
                                                         have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q33 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.q) q32
                                                         have q34 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
                                                         have q35 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q19 q30) q33 q34
                                                         have q36 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q35 (And.left (And.right (And.right (tiny g))))
                                                         have q37 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1000000, 0, 0⟩) rfl
                                                         have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
                                                         have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q31) rfl
                                                         have q40 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q31)
                                                         have q41 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q38 q39 q40
                                                         have q42 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q36 q37 q41
                                                         let q43 := RankCircuits.Cash.Proof.pre C.δ 1 RankCircuits.Cash.Proof.eps
                                                         have q44 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q45 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.δ) q44
                                                         let q46 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43
                                                         have q47 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q31) q46
                                                         have q48 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.q) q45 q47
                                                         have q49 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q48 (And.left (And.right (tiny g)))
                                                         have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q31) rfl
                                                         have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q43) rfl
                                                         have q52 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q31) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q43)
                                                         have q53 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q50 q51 q52
                                                         have q54 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q49 q37 q53
                                                         have q55 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q42 q54 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
                                                           (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q31 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                         have q56 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q12
                                                         have q57 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q43)
                                                         have q58 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.δ) q56 q57
                                                         have q59 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q58 (And.left (tiny g))
                                                         have q60 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨999999, 0, 0⟩) rfl
                                                         have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999999, 0, 0⟩) (⟨999999, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q43) rfl
                                                         have q62 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q59 q60 q61
                                                         have q63 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q43 (⟨0, 1000000, 0⟩) (⟨999999, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q64 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q46
                                                         have q65 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q55 q62 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q63 q64)
                                                         have q68 := fun (q66 : 0 < C.δ⁻¹) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _
                                                           (@RankCircuits.Cash.Proof.normAtom ℝ q2 (C.δ⁻¹)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q12) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q66
                                                         have q70 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q45 (@RankCircuits.Cash.Proof.azl ℝ q2 q46)
                                                         have q72 := fun (q69 : C.δ ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q70 q69
                                                         have q73 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q2 C.δ)
                                                         have q75 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q77 := fun (q74 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q46) => have q76 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q74 q59 q75 :);
                                                           (RankCircuits.Cash.Proof.hfalse q76 :)
                                                         have q78 := Or.resolve_right (Or.imp q68 q72 (And.left (And.right q73))) q77
                                                         have q79 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q65 q78 q9
                                                         have q81 := fun (q1 : ¬0 < (1 - C.δ) / C.δ) => have q17 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q16 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                                                           have q80 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q17 q79 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                           (@RankCircuits.Cash.Proof.cLeaf ℝ _ q4 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q12) :); (RankCircuits.Cash.Proof.hfalse q80 :)
                                                         exact Classical.byContradiction q81)

lemma hue : (C.tint h).Good :=
  ⟨g.pos,g.le,g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos_w.le,
    fun e => (g.pos_w.ne' e).elim⟩

set_option maxHeartbeats 4000000 in
lemma gx (i : C.I) :
    Facet.GoodX (grouping A) (C.tint h) C.χ (C.a h i) (C.X h i) := by
  have t := g.tiny
  refine ⟨spot_good (by (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1
                         let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                         have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                         have q4 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                         have q5 := @RankCircuits.Cash.Proof.normPowOne _ q2 _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 10)
                         have q6 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                         have q7 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q6 rfl
                         have q8 := @RankCircuits.Cash.Proof.powDouble _ q2 _ _ _ _ q5 q7
                         have q9 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q6 rfl
                         have q10 := @RankCircuits.Cash.Proof.powSucc _ q2 _ _ _ _ _ q8 (@RankCircuits.Cash.Proof.normNat ℝ q2 10) q9
                         have q11 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q6 rfl
                         have q12 := @RankCircuits.Cash.Proof.powDouble _ q2 _ _ _ _ q10 q11
                         have q13 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q6 rfl
                         have q14 := @RankCircuits.Cash.Proof.invConst _ q2 _ _ _ q12 q13
                         have q15 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q6 rfl
                         have q16 := @RankCircuits.Cash.Proof.normMul _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q14 q15
                         let q17 := RankCircuits.Cash.Proof.pre C.q (nat_lit 1) RankCircuits.Cash.Proof.eps
                         have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q19 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.q) q18
                         have q20 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
                         have q21 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (Eq.trans q4 q16) q19 q20
                         have q22 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q21 (And.left (And.right (And.right t)))
                         have q23 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                         have q24 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨999999, 0, 999999⟩) rfl
                         have q25 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨999999, 0, 999999⟩) (⟨999999, 0, 999999⟩) q6 rfl
                         have q26 := @RankCircuits.Cash.Proof.hmul _ q2 _ _ _ _ _ q23 q24 q25
                         let q27 := RankCircuits.Cash.Proof.pre C.δ (nat_lit 1) RankCircuits.Cash.Proof.eps
                         have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q29 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.δ) q28
                         let q30 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q17
                         let q31 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q27
                         have q32 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.q) q29 (@RankCircuits.Cash.Proof.aj ℝ q2 q30 q31)
                         have q33 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q32 (And.left (And.right t))
                         have q34 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨999999, 0, 999999⟩ RankCircuits.Cash.Proof.eps) q30
                         have q35 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨999999, 0, 999999⟩ RankCircuits.Cash.Proof.eps) q30) q31
                         have q36 := @RankCircuits.Cash.Proof.right0 _ q2 _ _ _ _ _ q34 q35
                         have q37 := @RankCircuits.Cash.Proof.hadd _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q26 q33 q36
                         have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q40 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                         have q41 := @RankCircuits.Cash.Proof.both _ q2 _ _ _ _ _ _ _ q38 q39 q40
                         have q42 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q31
                         have q43 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q29 q42
                         have q44 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ q43 q41
                         have q45 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27))
                         have q46 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q44 q45
                         have q48 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨999999, 0, 999999⟩) (⟨0, 1, 0⟩) (⟨0, 1, 999999⟩) rfl
                         have q49 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q30
                         have q50 := @RankCircuits.Cash.Proof.left0 _ q2 _ _ _ _ _ q48 q49
                         have q51 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q30)
                         have q52 := @RankCircuits.Cash.Proof.both _ q2 _ _ _ _ _ _ _ q50 q39 q51
                         have q54 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) rfl
                         have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q56 := @RankCircuits.Cash.Proof.both _ q2 _ _ _ _ _ _ _ q54 q55 q40
                         have q58 := fun (q1 : ¬0 < 1 - C.δ) => have q47 := (@RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q46 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                           have q53 := (@RankCircuits.Cash.Proof.hadd _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q37 q47 q52 :); have q57 := (@RankCircuits.Cash.Proof.hadd _ q2 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q22 q53 q56 :);
                           (@RankCircuits.Cash.Proof.hfalse _ q2 q57 :)
                         exact Classical.byContradiction q58)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                    rename_i qi1
                                                                    let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                    let q3 := RankCircuits.Cash.Proof.pre h (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                                    have q4 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q5 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 h) q4
                                                                    let q6 := RankCircuits.Cash.Proof.pre C.q (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                                    have q7 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                                                    have q8 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.q) q5 q7
                                                                    have q9 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q8 (And.right (And.right (And.right (And.right t))))
                                                                    have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                    have q11 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                                                                    have q12 := @RankCircuits.Cash.Proof.normPowOne _ q2 _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 10)
                                                                    have q13 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                                                    have q14 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q13 rfl
                                                                    have q15 := @RankCircuits.Cash.Proof.powDouble _ q2 _ _ _ _ q12 q14
                                                                    have q16 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q13 rfl
                                                                    have q17 := @RankCircuits.Cash.Proof.powSucc _ q2 _ _ _ _ _ q15 (@RankCircuits.Cash.Proof.normNat ℝ q2 10) q16
                                                                    have q18 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q13 rfl
                                                                    have q19 := @RankCircuits.Cash.Proof.powDouble _ q2 _ _ _ _ q17 q18
                                                                    have q20 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q13 rfl
                                                                    have q21 := @RankCircuits.Cash.Proof.invConst _ q2 _ _ _ q19 q20
                                                                    have q22 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q13 rfl
                                                                    have q23 := @RankCircuits.Cash.Proof.normMul _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q21 q22
                                                                    have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q25 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.q) q24
                                                                    let q26 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q6
                                                                    have q27 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) q26
                                                                    have q28 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (Eq.trans q11 q23) q25 q27
                                                                    have q29 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q28 (And.left (And.right (And.right t)))
                                                                    have q30 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1000000, 0, 0⟩) rfl
                                                                    have q31 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
                                                                    have q32 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q6) rfl
                                                                    have q33 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q6)
                                                                    have q34 := @RankCircuits.Cash.Proof.mulL _ q2 _ _ _ _ _ _ q31 q32 q33
                                                                    have q35 := @RankCircuits.Cash.Proof.hmul _ q2 _ _ _ _ _ q29 q30 q34
                                                                    let q36 := RankCircuits.Cash.Proof.pre C.δ (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                                    have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q38 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.δ) q37
                                                                    have q39 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q36)
                                                                    have q40 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.q) q38 q39
                                                                    have q41 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q40 (And.left (And.right t))
                                                                    have q42 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨999999, 0, 0⟩) rfl
                                                                    have q43 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨999999, 0, 0⟩) (⟨999999, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q6) rfl
                                                                    have q44 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨999999, 0, 0⟩) (⟨0, 999999, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q36) rfl
                                                                    have q45 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨999999, 0, 0⟩ q6) (RankCircuits.Cash.Proof.leaf ⟨0, 999999, 0⟩ q36)
                                                                    have q46 := @RankCircuits.Cash.Proof.mulL _ q2 _ _ _ _ _ _ q43 q44 q45
                                                                    have q47 := @RankCircuits.Cash.Proof.hmul _ q2 _ _ _ _ _ q41 q42 q46
                                                                    have q48 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q6 (⟨0, 1000000, 0⟩) (⟨999999, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q49 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q26
                                                                    have q50 := @RankCircuits.Cash.Proof.left1 _ q2 _ _ _ _ _ q48 q49
                                                                    let q51 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q26
                                                                    have q52 := @RankCircuits.Cash.Proof.aj ℝ q2 q51 (RankCircuits.Cash.Proof.leaf ⟨0, 999999, 0⟩ q36)
                                                                    have q53 := @RankCircuits.Cash.Proof.right0 _ q2 _ _ _ _ _ q50 q52
                                                                    have q54 := @RankCircuits.Cash.Proof.hadd _ q2 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q35 q47 q53
                                                                    have q55 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                                                    have q56 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q55
                                                                    have q57 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q36)
                                                                    have q58 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.δ) q56 q57
                                                                    have q59 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ q58 (And.left t)
                                                                    have q60 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨999999, 0, 0⟩) (⟨999999, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q36) rfl
                                                                    have q61 := @RankCircuits.Cash.Proof.hmul _ q2 _ _ _ _ _ q59 q42 q60
                                                                    have q62 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q36 (⟨0, 999999, 0⟩) (⟨999999, 0, 0⟩) rfl
                                                                    have q63 := @RankCircuits.Cash.Proof.left1 ℝ q2 q51 (RankCircuits.Cash.Proof.leaf ⟨0, 999999, 0⟩ q36) (RankCircuits.Cash.Proof.leaf
                                                                      ⟨999999, 0, 0⟩ q36) RankCircuits.Cash.Proof.z q51 q62 (@RankCircuits.Cash.Proof.azr ℝ q2 q51)
                                                                    have q64 := @RankCircuits.Cash.Proof.hadd ℝ q2 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.node q51
                                                                      (RankCircuits.Cash.Proof.leaf ⟨0, 999999, 0⟩ q36)) (RankCircuits.Cash.Proof.leaf ⟨999999, 0, 0⟩ q36) q51 q54 q61 q63
                                                                    have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q66 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q65
                                                                    have q67 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                    have q68 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 h) q66 q67
                                                                    have q70 := @RankCircuits.Cash.Proof.left0 _ q2 _ _ _ _ _ q65 (@RankCircuits.Cash.Proof.azl ℝ q2 q26)
                                                                    have q71 := @RankCircuits.Cash.Proof.aj ℝ q2 q26 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                                                    have q72 := @RankCircuits.Cash.Proof.right0 _ q2 _ _ _ _ _ q70 q71
                                                                    have q74 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have q75 := @RankCircuits.Cash.Proof.both _ q2 _ _ _ _ _ _ _ q24 q74 q55
                                                                    have q77 := fun (q1 : ¬h ≤ 1) => have q69 := (@RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ q68 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                                      have q73 := (@RankCircuits.Cash.Proof.hadd _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q64 q69 q72 :);
                                                                      have q76 := (@RankCircuits.Cash.Proof.hadd _ q2 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q9 q73 q75 :); (@RankCircuits.Cash.Proof.hfalse _ q2 q76 :)
                                                                    exact Classical.byContradiction q77)) (Sector.zero_mem_cone _),
    spot_offers (by (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                     have q4 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                     have q5 := @RankCircuits.Cash.Proof.normPowOne _ q2 _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 10)
                     have q6 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                     have q7 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q6 rfl
                     have q8 := @RankCircuits.Cash.Proof.powDouble _ q2 _ _ _ _ q5 q7
                     have q9 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q6 rfl
                     have q10 := @RankCircuits.Cash.Proof.powSucc _ q2 _ _ _ _ _ q8 (@RankCircuits.Cash.Proof.normNat ℝ q2 10) q9
                     have q11 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q6 rfl
                     have q12 := @RankCircuits.Cash.Proof.powDouble _ q2 _ _ _ _ q10 q11
                     have q13 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q6 rfl
                     have q14 := @RankCircuits.Cash.Proof.invConst _ q2 _ _ _ q12 q13
                     have q15 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q6 rfl
                     have q16 := @RankCircuits.Cash.Proof.normMul _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q14 q15
                     let q17 := RankCircuits.Cash.Proof.pre C.q (nat_lit 1) RankCircuits.Cash.Proof.eps
                     have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q19 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.q) q18
                     have q20 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
                     have q21 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (Eq.trans q4 q16) q19 q20
                     have q22 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q21 (And.left (And.right (And.right t)))
                     have q23 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                     have q24 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨999999, 0, 999999⟩) rfl
                     have q25 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨999999, 0, 999999⟩) (⟨999999, 0, 999999⟩) q6 rfl
                     have q26 := @RankCircuits.Cash.Proof.hmul _ q2 _ _ _ _ _ q23 q24 q25
                     let q27 := RankCircuits.Cash.Proof.pre C.δ (nat_lit 1) RankCircuits.Cash.Proof.eps
                     have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q29 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.δ) q28
                     let q30 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q17
                     let q31 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q27
                     have q32 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.q) q29 (@RankCircuits.Cash.Proof.aj ℝ q2 q30 q31)
                     have q33 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q32 (And.left (And.right t))
                     have q34 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨999999, 0, 999999⟩ RankCircuits.Cash.Proof.eps) q30
                     have q35 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨999999, 0, 999999⟩ RankCircuits.Cash.Proof.eps) q30) q31
                     have q36 := @RankCircuits.Cash.Proof.right0 _ q2 _ _ _ _ _ q34 q35
                     have q37 := @RankCircuits.Cash.Proof.hadd _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q26 q33 q36
                     have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q40 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                     have q41 := @RankCircuits.Cash.Proof.both _ q2 _ _ _ _ _ _ _ q38 q39 q40
                     have q42 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q31
                     have q43 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q29 q42
                     have q44 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ q43 q41
                     have q45 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27))
                     have q46 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q44 q45
                     have q48 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨999999, 0, 999999⟩) (⟨0, 1, 0⟩) (⟨0, 1, 999999⟩) rfl
                     have q49 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q30
                     have q50 := @RankCircuits.Cash.Proof.left0 _ q2 _ _ _ _ _ q48 q49
                     have q51 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q30)
                     have q52 := @RankCircuits.Cash.Proof.both _ q2 _ _ _ _ _ _ _ q50 q39 q51
                     have q54 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) rfl
                     have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q56 := @RankCircuits.Cash.Proof.both _ q2 _ _ _ _ _ _ _ q54 q55 q40
                     have q58 := fun (q1 : ¬0 < 1 - C.δ) => have q47 := (@RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q46 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                       have q53 := (@RankCircuits.Cash.Proof.hadd _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q37 q47 q52 :); have q57 := (@RankCircuits.Cash.Proof.hadd _ q2 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q22 q53 q56 :);
                       (@RankCircuits.Cash.Proof.hfalse _ q2 q57 :)
                     exact Classical.byContradiction q58)) g.pos g.le (by (set_option backward.isDefEq.respectTransparency false in
                                                                           rename_i qi1
                                                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                           let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                           have q4 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                                                                           have q5 := @RankCircuits.Cash.Proof.normPowOne _ q3 _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 10)
                                                                           have q6 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                                                           have q7 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q6 rfl
                                                                           have q8 := @RankCircuits.Cash.Proof.powDouble _ q3 _ _ _ _ q5 q7
                                                                           have q9 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q6 rfl
                                                                           have q10 := @RankCircuits.Cash.Proof.powSucc _ q3 _ _ _ _ _ q8 (@RankCircuits.Cash.Proof.normNat ℝ q3 10) q9
                                                                           have q11 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q6 rfl
                                                                           have q12 := @RankCircuits.Cash.Proof.powDouble _ q3 _ _ _ _ q10 q11
                                                                           have q13 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q6 rfl
                                                                           have q14 := @RankCircuits.Cash.Proof.invConst _ q3 _ _ _ q12 q13
                                                                           have q15 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q6 rfl
                                                                           have q16 := @RankCircuits.Cash.Proof.normMul _ q3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q14 q15
                                                                           let q17 := RankCircuits.Cash.Proof.pre C.q (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                                           have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                           have q19 := @RankCircuits.Cash.Proof.normNeg _ q3 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 C.q) q18
                                                                           have q20 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
                                                                           have q21 := @RankCircuits.Cash.Proof.normSub _ q3 _ _ _ _ _ (Eq.trans q4 q16) q19 q20
                                                                           have q22 := @RankCircuits.Cash.Proof.certify _ q3 RankCircuits.Cash.Proof.Kind.ge _ _ _ q21 (And.left (And.right (And.right t)))
                                                                           have q23 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl
                                                                           have q24 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨99999, 0, 999999⟩) rfl
                                                                           have q25 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨1, 0, 0⟩) (⟨99999, 0, 999999⟩) (⟨99999, 0, 999999⟩) q6 rfl
                                                                           have q26 := @RankCircuits.Cash.Proof.hmul _ q3 _ _ _ _ _ q23 q24 q25
                                                                           have q27 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) q6 rfl
                                                                           have q28 := @RankCircuits.Cash.Proof.invConst _ q3 _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 10) q27
                                                                           have q29 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) q6 rfl
                                                                           have q30 := @RankCircuits.Cash.Proof.normMul _ q3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q28 q29
                                                                           have q31 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 1 10) q30
                                                                           have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) rfl
                                                                           have q33 := @RankCircuits.Cash.Proof.normNeg _ q3 _ _ _ q31 q32
                                                                           have q34 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 9⟩ RankCircuits.Cash.Proof.eps)
                                                                           have q35 := @RankCircuits.Cash.Proof.normSub _ q3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 C.q) q33 q34
                                                                           have q37 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨99999, 0, 999999⟩) (⟨0, 1, 9⟩) (⟨0, 1, 999999⟩) rfl
                                                                           have q38 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17)
                                                                           have q39 := @RankCircuits.Cash.Proof.right0 _ q3 _ _ _ _ _ q37 q38
                                                                           have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) rfl
                                                                           have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                           have q43 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                                                           have q44 := @RankCircuits.Cash.Proof.both _ q3 _ _ _ _ _ _ _ q41 q42 q43
                                                                           have q46 := fun (q1 : ¬C.q ≤ 1 / 10) => have q36 := (@RankCircuits.Cash.Proof.certify _ q3 RankCircuits.Cash.Proof.Kind.gt _ _ _ q35
                                                                             (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q40 := (@RankCircuits.Cash.Proof.hadd _ q3 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q26 q36 q39 :);
                                                                             have q45 := (@RankCircuits.Cash.Proof.hadd _ q3 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q22 q40 q44 :); (@RankCircuits.Cash.Proof.hfalse _ q3 q45 :)
                                                                           exact Classical.byContradiction q46))
      (by (set_option backward.isDefEq.respectTransparency false in
           rename_i qi1
           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
           let q3 := (1 - 4 * C.q) * h
           let q4 := 1 - C.δ
           let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
           let q6 := RankCircuits.Cash.Proof.pre C.q (nat_lit 1) RankCircuits.Cash.Proof.eps
           have q7 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q6) rfl
           have q8 := @RankCircuits.Cash.Proof.normMul _ q5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 4) (@RankCircuits.Cash.Proof.normAtom ℝ q5 C.q) q7
           have q9 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
           have q10 := @RankCircuits.Cash.Proof.normNeg _ q5 _ _ _ q8 q9
           have q11 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q6)
           have q12 := @RankCircuits.Cash.Proof.normSub _ q5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q10 q11
           have q13 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre h 1 RankCircuits.Cash.Proof.eps)
           have q14 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
           have q15 := @RankCircuits.Cash.Proof.preL _ q5 C.q _ _ _ 1 q13
           have q16 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) q15 rfl
           have q17 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre h 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre C.q 1
             (RankCircuits.Cash.Proof.pre h 1 RankCircuits.Cash.Proof.eps)))
           have q18 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q14 q16 q17
           have q19 := @RankCircuits.Cash.Proof.normMul _ q5 _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.normAtom ℝ q5 h) q18
           have q20 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Sector.mass (C.K i))
           let q21 := RankCircuits.Cash.Proof.pre (Sector.mass (C.K i)) (nat_lit 1) RankCircuits.Cash.Proof.eps
           have q22 := @RankCircuits.Cash.Proof.preL _ q5 h _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q21)
           have q23 := @RankCircuits.Cash.Proof.preL _ q5 C.q _ _ _ 1 q22
           have q24 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) q23 (@Eq.refl Bool true)
           have q25 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
           let q26 := RankCircuits.Cash.Proof.pre h (nat_lit 1) q21
           let q27 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q26
           let q28 := RankCircuits.Cash.Proof.pre C.q (nat_lit 1) q26
           let q29 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 4, d := nat_lit 0 } q28
           have q30 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q25 q24 (@RankCircuits.Cash.Proof.ajs ℝ q5 q27 q29)
           have q31 := @RankCircuits.Cash.Proof.normMul _ q5 _ _ _ _ _ q19 q20 q30
           let q32 := q4⁻¹
           let q33 := RankCircuits.Cash.Proof.pre q32 (nat_lit 1) RankCircuits.Cash.Proof.eps
           have q34 := @RankCircuits.Cash.Proof.preL _ q5 h _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q33)
           have q35 := @RankCircuits.Cash.Proof.preL _ q5 C.q _ _ _ 1 q34
           have q36 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) q35 (@Eq.refl Bool true)
           have q37 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
           let q38 := RankCircuits.Cash.Proof.pre h (nat_lit 1) q33
           let q39 := RankCircuits.Cash.Proof.pre C.q (nat_lit 1) q38
           have q40 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q38) (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q39)
           have q41 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q37 q36 q40
           have q42 := @RankCircuits.Cash.Proof.normMul _ q5 _ _ _ _ _ q19 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q32) q41
           have q43 := @Eq.trans ℝ (q3 / q4) (q3 * q32) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q39) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q38)) (@RankCircuits.Cash.Rules.div_rule ℝ q5 q3 q4) q42
           have q44 := @RankCircuits.Cash.Proof.preL _ q5 q32 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q21)
           have q45 := @RankCircuits.Cash.Proof.preL _ q5 C.q _ _ _ 1 (@RankCircuits.Cash.Proof.preL _ q5 h _ _ _ 1 q44)
           have q46 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) q45 (@Eq.refl Bool true)
           have q47 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL _ q5 h _ _ _ 1 q44) rfl
           let q48 := RankCircuits.Cash.Proof.pre q32 (nat_lit 1) q21
           let q49 := RankCircuits.Cash.Proof.pre h (nat_lit 1) q48
           let q50 := RankCircuits.Cash.Proof.pre C.q (nat_lit 1) q49
           let q51 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 4, d := nat_lit 0 } q50
           let q52 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q49
           have q53 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q46 q47 (@RankCircuits.Cash.Proof.ajs ℝ q5 q51 q52)
           have q54 := @RankCircuits.Cash.Proof.normMul _ q5 _ _ _ _ _ q43 q20 q53
           have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q50 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
           have q57 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
           let q58 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q49
           let q59 := RankCircuits.Cash.Proof.leaf { p := nat_lit 4, n := nat_lit 0, d := nat_lit 0 } q50
           have q60 := @RankCircuits.Cash.Proof.both ℝ q5 q52 q51 q58 q59 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q55 q56 q57
           have q61 := @RankCircuits.Cash.Proof.normNeg _ q5 _ _ _ q54 q60
           have q62 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q58 q29) (RankCircuits.Cash.Proof.node q27 q59)
           have q63 := @RankCircuits.Cash.Proof.both _ q5 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q29 q58) (@RankCircuits.Cash.Proof.aj ℝ q5 q27 q59) q62
           have q64 := @RankCircuits.Cash.Proof.normSub _ q5 _ _ _ _ _ q31 q61 q63
           have q67 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           let q68 := RankCircuits.Cash.Proof.pre C.δ (nat_lit 1) RankCircuits.Cash.Proof.eps
           have q69 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q70 := @RankCircuits.Cash.Proof.both _ q5 _ _ _ _ _ _ _ q67 q69 q57
           have q71 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q72 := @RankCircuits.Cash.Proof.normNeg _ q5 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 C.δ) q71
           let q73 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q68
           have q74 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q73
           have q75 := @RankCircuits.Cash.Proof.normSub _ q5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q72 q74
           have q76 := @RankCircuits.Cash.Proof.normNeg _ q5 _ _ _ q75 q70
           let q77 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } RankCircuits.Cash.Proof.eps)
             (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q68)
           have q78 := @RankCircuits.Cash.Proof.normSub _ q5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q76 (@RankCircuits.Cash.Proof.azl ℝ q5 q77)
           have q80 := fun (q66 : q4 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q78 q66
           have q82 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q33) rfl
           have q83 := @RankCircuits.Cash.Proof.preL _ q5 C.δ _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q33)
           have q84 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q83 (@Eq.refl Bool true)
           let q85 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q33
           let q86 := RankCircuits.Cash.Proof.pre C.δ (nat_lit 1) q33
           have q87 := @RankCircuits.Cash.Proof.ajs ℝ q5 q85 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q86)
           have q88 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q82 q84 q87
           have q89 := @RankCircuits.Cash.Proof.normMul _ q5 _ _ _ _ _ q75 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q32) q88
           have q90 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q91 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q92 := @RankCircuits.Cash.Proof.both ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q86) q85 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q86) (RankCircuits.Cash.Proof.leaf
             ⟨0, 1, 0⟩ q33) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q90 q91 q57
           have q93 := @RankCircuits.Cash.Proof.normNeg _ q5 _ _ _ q89 q92
           have q94 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q86) (RankCircuits.Cash.Proof.leaf
             ⟨0, 1, 0⟩ q33))
           have q95 := @RankCircuits.Cash.Proof.normSub _ q5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q93 q94
           have q97 := fun (q81 : q4 * q32 = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q95 q81
           have q98 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q4)
           have q99 := Or.imp q80 q97 (And.right (And.right (And.right q98)))
           have q101 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
           have q102 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
           have q103 := @RankCircuits.Cash.Proof.normPowOne _ q5 _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 10)
           have q104 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
           have q105 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q104 rfl
           have q106 := @RankCircuits.Cash.Proof.powDouble _ q5 _ _ _ _ q103 q105
           have q107 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q104 rfl
           have q108 := @RankCircuits.Cash.Proof.powSucc _ q5 _ _ _ _ _ q106 (@RankCircuits.Cash.Proof.normNat ℝ q5 10) q107
           have q109 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q104 rfl
           have q110 := @RankCircuits.Cash.Proof.powDouble _ q5 _ _ _ _ q108 q109
           have q111 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q104 rfl
           have q112 := @RankCircuits.Cash.Proof.invConst _ q5 _ _ _ q110 q111
           have q113 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q104 rfl
           have q114 := @RankCircuits.Cash.Proof.normMul _ q5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q112 q113
           have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q116 := @RankCircuits.Cash.Proof.normNeg _ q5 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 C.q) q115
           have q117 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
           have q118 := @RankCircuits.Cash.Proof.normSub _ q5 _ _ _ _ _ (Eq.trans q102 q114) q116 q117
           have q119 := @RankCircuits.Cash.Proof.certify _ q5 RankCircuits.Cash.Proof.Kind.ge _ _ _ q118 (And.left (And.right (And.right t)))
           have q120 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1000000, 0, 0⟩) rfl
           have q121 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
           have q122 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q6) rfl
           let q123 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1000000, d := nat_lit 0 } q6
           have q124 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q123
           have q125 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q121 q122 q124
           have q126 := @RankCircuits.Cash.Proof.hmul _ q5 _ _ _ _ _ q119 q120 q125
           have q127 := @RankCircuits.Cash.Proof.normNeg _ q5 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q57
           have q128 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q68)
           have q129 := @RankCircuits.Cash.Proof.normSub _ q5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 C.δ) q127 q128
           have q130 := @RankCircuits.Cash.Proof.certify _ q5 RankCircuits.Cash.Proof.Kind.gt _ _ _ q129 (And.left t)
           have q131 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨999999, 0, 0⟩) rfl
           have q132 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨999999, 0, 0⟩) (⟨999999, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q68) rfl
           have q133 := @RankCircuits.Cash.Proof.hmul _ q5 _ _ _ _ _ q130 q131 q132
           have q134 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨999999, 0, 0⟩ q68)
           have q135 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨999999, 0, 0⟩ q68)) q123
           have q136 := @RankCircuits.Cash.Proof.left0 _ q5 _ _ _ _ _ q134 q135
           have q137 := @RankCircuits.Cash.Proof.hadd _ q5 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q126 q133 q136
           have q138 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6) q73
           have q139 := @RankCircuits.Cash.Proof.normSub _ q5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 C.q) q72 q138
           have q140 := @RankCircuits.Cash.Proof.certify _ q5 RankCircuits.Cash.Proof.Kind.ge _ _ _ q139 (And.left (And.right t))
           have q141 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q68) rfl
           have q142 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q6) rfl
           have q143 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q68) (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q6)
           have q144 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q141 q142 q143
           have q145 := @RankCircuits.Cash.Proof.hmul _ q5 _ _ _ _ _ q140 q120 q144
           have q146 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
           have q147 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q68 (⟨999999, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1, 0⟩) rfl
           have q148 := @RankCircuits.Cash.Proof.left1 _ q5 _ _ _ _ _ q147 q74
           have q149 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q73)
           have q150 := @RankCircuits.Cash.Proof.both _ q5 _ _ _ _ _ _ _ q148 q146 q149
           have q151 := @RankCircuits.Cash.Proof.hadd _ q5 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q137 q145 q150
           have q152 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q153 := @RankCircuits.Cash.Proof.both _ q5 _ _ _ _ _ _ _ q152 q71 q57
           have q155 := fun (q100 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q77) => have q154 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q100 q151 q153 :);
             (RankCircuits.Cash.Proof.hfalse q154 :)
           have q156 := @RankCircuits.Cash.Proof.preL _ q5 C.δ _ _ _ 1 q44
           have q157 := @RankCircuits.Cash.Proof.preR ℝ q5 h q86 q21 (RankCircuits.Cash.Proof.pre C.δ 1 q48) 1 q156
           have q158 := @RankCircuits.Cash.Proof.preR _ q5 C.q _ _ _ 1 q157
           have q159 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q158 (@Eq.refl Bool true)
           have q160 := @RankCircuits.Cash.Proof.preR ℝ q5 C.q q33 q26 q49 1 (@RankCircuits.Cash.Proof.preR _ q5 h _ _ _ 1 q44)
           have q161 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q160 (@Eq.refl Bool true)
           let q162 := RankCircuits.Cash.Proof.pre h (nat_lit 1) (RankCircuits.Cash.Proof.pre C.δ (nat_lit 1) q48)
           let q163 := RankCircuits.Cash.Proof.pre C.q (nat_lit 1) q162
           let q164 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q163
           let q165 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q50
           have q166 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q159 q161 (@RankCircuits.Cash.Proof.ajs ℝ q5 q164 q165)
           have q167 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) (⟨0, 1, 3⟩) q157 rfl
           have q168 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) (@RankCircuits.Cash.Proof.preR _ q5 h _ _ _ 1 q44) rfl
           let q169 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 3 } q162
           let q170 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 3 } q49
           have q171 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q167 q168 (@RankCircuits.Cash.Proof.aj ℝ q5 q169 q170)
           let q172 := RankCircuits.Cash.Proof.node q165 q164
           have q173 := @RankCircuits.Cash.Proof.ajs ℝ q5 q172 (RankCircuits.Cash.Proof.node q169 q170)
           have q174 := @RankCircuits.Cash.Proof.mulR _ q5 _ _ _ _ _ _ q166 q171 q173
           have q175 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q28) (@Eq.refl Bool true)
           have q176 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) (⟨0, 1, 3⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q26) (@Eq.refl Bool true)
           let q177 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q28
           let q178 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 3 } q26
           have q179 := @RankCircuits.Cash.Proof.mulR _ q5 _ _ _ _ _ _ q175 q176 (@RankCircuits.Cash.Proof.aj ℝ q5 q177 q178)
           let q180 := RankCircuits.Cash.Proof.node q170 q177
           have q181 := @RankCircuits.Cash.Proof.right1 _ q5 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q177 q170) (@RankCircuits.Cash.Proof.aj ℝ q5 q169 q180)
           have q182 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q169 q180) (RankCircuits.Cash.Proof.node q178 q172)
           have q183 := @RankCircuits.Cash.Proof.both _ q5 _ _ _ _ _ _ _ q181 (@RankCircuits.Cash.Proof.aj ℝ q5 q178 q172) q182
           have q184 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q179 q174 q183
           have q185 := @RankCircuits.Cash.Proof.heqMul _ q5 _ _ _ (Or.resolve_left q99 q155) q184
           have q186 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q162) (@Eq.refl Bool true)
           have q187 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q49) (@Eq.refl Bool true)
           have q188 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q28) (@Eq.refl Bool true)
           let q189 := RankCircuits.Cash.Proof.leaf { p := nat_lit 4, n := nat_lit 0, d := nat_lit 0 } q28
           have q190 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q187 q188 (@RankCircuits.Cash.Proof.aj ℝ q5 q52 q189)
           let q191 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q162
           let q192 := RankCircuits.Cash.Proof.node q52 q189
           have q193 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q186 q190 (@RankCircuits.Cash.Proof.aj ℝ q5 q191 q192)
           have q194 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q26) (@Eq.refl Bool true)
           have q195 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q50) (@Eq.refl Bool true)
           have q196 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q163) (@Eq.refl Bool true)
           let q197 := RankCircuits.Cash.Proof.leaf { p := nat_lit 4, n := nat_lit 0, d := nat_lit 0 } q163
           have q198 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q195 q196 (@RankCircuits.Cash.Proof.aj ℝ q5 q51 q197)
           let q199 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q26
           let q200 := RankCircuits.Cash.Proof.node q51 q197
           have q201 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q194 q198 (@RankCircuits.Cash.Proof.aj ℝ q5 q199 q200)
           have q202 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q191 q192) (RankCircuits.Cash.Proof.node q199 q200)
           have q203 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q193 q201 q202
           have q204 := @RankCircuits.Cash.Proof.heqMul _ q5 _ _ _ q185 q203
           have q205 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨999996, 0, 0⟩) rfl
           have q206 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨999996, 0, 0⟩) (⟨999996, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q68) rfl
           have q207 := @RankCircuits.Cash.Proof.hmul _ q5 _ _ _ _ _ q130 q205 q206
           have q208 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨999996, 0, 0⟩ q68)
           have q209 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨999996, 0, 0⟩ q68)) q123
           have q210 := @RankCircuits.Cash.Proof.left0 _ q5 _ _ _ _ _ q208 q209
           have q211 := @RankCircuits.Cash.Proof.hadd _ q5 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q126 q207 q210
           have q212 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨999996, 0, 0⟩) (⟨0, 999996, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q68) rfl
           have q213 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨999996, 0, 0⟩) (⟨999996, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q6) rfl
           have q214 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 999996, 0⟩ q68) (RankCircuits.Cash.Proof.leaf ⟨999996, 0, 0⟩ q6)
           have q215 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q212 q213 q214
           have q216 := @RankCircuits.Cash.Proof.hmul _ q5 _ _ _ _ _ q140 q205 q215
           have q217 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q68 (⟨999996, 0, 0⟩) (⟨0, 999996, 0⟩) rfl
           have q218 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
           have q219 := @RankCircuits.Cash.Proof.left1 _ q5 _ _ _ _ _ q217 q218
           have q220 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q6 (⟨0, 1000000, 0⟩) (⟨999996, 0, 0⟩) (⟨0, 4, 0⟩) rfl
           have q221 := @RankCircuits.Cash.Proof.both _ q5 _ _ _ _ _ _ _ q219 q220 q11
           have q222 := @RankCircuits.Cash.Proof.hadd _ q5 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q211 q216 q221
           have q223 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre h 1 RankCircuits.Cash.Proof.eps))
           have q224 := @RankCircuits.Cash.Proof.normSub _ q5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 h) q127 q223
           have q225 := @RankCircuits.Cash.Proof.certify _ q5 RankCircuits.Cash.Proof.Kind.gt _ _ _ q224 (And.left (And.right (And.right (And.right t))))
           have q226 := @RankCircuits.Cash.Proof.hmul _ q5 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q222 q225 q18
           have q228 := @RankCircuits.Cash.Proof.normNeg _ q5 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q57
           have q229 := @RankCircuits.Cash.Proof.normSub ℝ q5 q32 0 q85 RankCircuits.Cash.Proof.z q85 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q32) q228 (@RankCircuits.Cash.Proof.azr ℝ q5 q85)
           have q231 := fun (q227 : 0 < q32) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q229 q227
           have q234 := fun (q232 : q4 ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q78 q232
           have q237 := fun (q235 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q77) => RankCircuits.Cash.Proof.hfalse (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ q77 _ _ q235 q151 q153)
           have q238 := Or.resolve_right (Or.imp q231 q234 (And.left (And.right q98))) q237
           have q239 := @RankCircuits.Cash.Proof.hmul _ q5 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q226 q238 q41
           have q240 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 3⟩) rfl
           have q241 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q39) (@Eq.refl Bool true)
           have q242 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q38) (@Eq.refl Bool true)
           have q243 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q39) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ q38)
           have q244 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q241 q242 q243
           have q245 := @RankCircuits.Cash.Proof.hmul _ q5 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q239 q240 q244
           have q246 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21)
           have q247 := @RankCircuits.Cash.Proof.normSub _ q5 _ _ _ _ _ q20 q127 q246
           have q248 := @RankCircuits.Cash.Proof.certify _ q5 RankCircuits.Cash.Proof.Kind.gt _ _ _ q247 (@Sector.mass_pos ι qi1 (C.K i))
           have q249 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q45 rfl
           have q250 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (@RankCircuits.Cash.Proof.preL _ q5 h _ _ _ 1 q44) rfl
           have q251 := @RankCircuits.Cash.Proof.mulL ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q39) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ q38) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21) q165 q170
             (RankCircuits.Cash.Proof.node q170 q165) q249 q250 (@RankCircuits.Cash.Proof.ajs ℝ q5 q165 q170)
           have q252 := @RankCircuits.Cash.Proof.hmul _ q5 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q245 q248 q251
           have q253 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl
           have q254 := @RankCircuits.Cash.Proof.mulL ℝ q5 q170 q165 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ RankCircuits.Cash.Proof.eps) q52 q51 (RankCircuits.Cash.Proof.node q52 q51) q187 q195 (@RankCircuits.Cash.Proof.aj ℝ q5 q52 q51)
           have q255 := @RankCircuits.Cash.Proof.hmul _ q5 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q252 q253 q254
           have q256 := @RankCircuits.Cash.Proof.preR ℝ q5 C.δ q48 RankCircuits.Cash.Proof.eps q48 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q48)
           have q257 := @RankCircuits.Cash.Proof.preL ℝ q5 h q48 q68 (RankCircuits.Cash.Proof.pre C.δ 1 q48) 1 q256
           have q258 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q257 (@Eq.refl Bool true)
           have q259 := @RankCircuits.Cash.Proof.preL _ q5 C.q _ _ _ 1 q257
           have q260 := @RankCircuits.Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) q259 (@Eq.refl Bool true)
           have q261 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q162) (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q163)
           have q262 := @RankCircuits.Cash.Proof.mulL _ q5 _ _ _ _ _ _ q258 q260 q261
           have q263 := @RankCircuits.Cash.Proof.hmul _ q5 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q255 q130 q262
           have q264 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q162 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q265 := @RankCircuits.Cash.Proof.left0 ℝ q5 q191 q192 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q162) RankCircuits.Cash.Proof.z q192 q264 (@RankCircuits.Cash.Proof.azl ℝ q5 q192)
           have q266 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q163 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
           have q267 := @RankCircuits.Cash.Proof.left1 ℝ q5 q51 q197 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q163) RankCircuits.Cash.Proof.z q51 q266 (@RankCircuits.Cash.Proof.azr ℝ q5 q51)
           have q268 := @RankCircuits.Cash.Proof.left1 _ q5 _ _ _ _ _ q267 (@RankCircuits.Cash.Proof.aj ℝ q5 q199 q51)
           have q269 := @RankCircuits.Cash.Proof.aj ℝ q5 q192 (RankCircuits.Cash.Proof.node q199 q51)
           have q270 := @RankCircuits.Cash.Proof.both _ q5 _ _ _ _ _ _ _ q265 q268 q269
           have q271 := @RankCircuits.Cash.Proof.hadd _ q5 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q204 q263 q270
           have q272 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q273 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q28 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
           have q274 := @RankCircuits.Cash.Proof.both ℝ q5 q58 q29 q52 q189 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q272 q273 q57
           have q275 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q276 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q50 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
           have q277 := @RankCircuits.Cash.Proof.both ℝ q5 q27 q59 q199 q51 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q275 q276 q57
           have q278 := @RankCircuits.Cash.Proof.both ℝ q5 (RankCircuits.Cash.Proof.node q58 q29) (RankCircuits.Cash.Proof.node q27 q59) q192
             (RankCircuits.Cash.Proof.node q199 q51) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q274 q277 q57
           have q280 := fun (q1 : ¬a C h i ≤ q3 / q4 * Sector.mass (C.K i)) => have q65 := (@RankCircuits.Cash.Proof.certify _ q5 RankCircuits.Cash.Proof.Kind.gt _ _ _ q64 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
             have q279 := (@RankCircuits.Cash.Proof.hadd _ q5 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q65 q271 q278 :); (@RankCircuits.Cash.Proof.hfalse _ q5 q279 :)
           exact Classical.byContradiction q280)),?_,?_,?_,fun e => (g.pos_w.ne' e).elim⟩
  · exact fun _ hp => ⟨_,rfl,Sector.cone_mono (g.cert.subset i)
      (cuff_cone (Sector.zero_mem_cone _) hp)⟩
  · intro p hp
    dsimp only [tint]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := p none - 1
     let q3 := |q2|
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q7 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q8 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q7
     let q9 := RankCircuits.Cash.Proof.pre (p none) (nat_lit 1) RankCircuits.Cash.Proof.eps
     let q10 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q9
     have q11 := @RankCircuits.Cash.Proof.ajs ℝ q6 q10 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q12 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 (p none)) q8 q11
     let q13 := RankCircuits.Cash.Proof.pre q3 (nat_lit 1) RankCircuits.Cash.Proof.eps
     have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q15 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q14
     let q16 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q13
     let q17 := RankCircuits.Cash.Proof.node q10 q16
     have q18 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q17
     have q19 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q10 q16) q18
     have q20 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ q12 q15 q19
     have q22 := fun (q5 : |q2| = q2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q20 q5
     have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q26 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
     have q27 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q24 q25 q26
     have q28 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ q12 q27
     let q29 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q9
     have q30 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q29 q16)
     have q31 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q29 q16) q30
     have q32 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ q28 q15 q31
     have q34 := fun (q23 : |q2| = -q2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q32 q23
     have q35 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q6 q2)
     let q37 := RankCircuits.Cash.Proof.pre C.δ (nat_lit 1) RankCircuits.Cash.Proof.eps
     have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q39 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q7 q38 q26
     have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q41 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 C.δ) q40
     let q42 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q37
     have q43 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q42
     have q44 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q41 q43
     have q45 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ q44 q39
     let q46 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q37
     have q47 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q10) q46
     have q48 := @RankCircuits.Cash.Proof.right0 _ q6 _ _ _ _ _ q11 q47
     have q49 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 (p none)) q45 q48
     have q50 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q27 q40 q26
     have q51 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ q49 q50
     let q52 := p none - (1 - C.δ)
     let q53 := RankCircuits.Cash.Proof.pre |q52| (nat_lit 1) RankCircuits.Cash.Proof.eps
     let q54 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q53
     have q55 := @RankCircuits.Cash.Proof.ajs ℝ q6 q54 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     let q56 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q54
     have q57 := @RankCircuits.Cash.Proof.right0 _ q6 _ _ _ _ _ q55 (@RankCircuits.Cash.Proof.aj ℝ q6 q56 q29)
     have q58 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q56 q29) q42
     have q59 := @RankCircuits.Cash.Proof.right0 _ q6 _ _ _ _ _ q57 q58
     have q60 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 (|q52|)) q51 q59
     have q61 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q6 q52)
     have q62 := @RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ q60 (And.left q61)
     have q63 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q64 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
     have q65 := @RankCircuits.Cash.Proof.normPowOne _ q6 _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 10)
     have q66 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
     have q67 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q66 rfl
     have q68 := @RankCircuits.Cash.Proof.powDouble _ q6 _ _ _ _ q65 q67
     have q69 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q66 rfl
     have q70 := @RankCircuits.Cash.Proof.powSucc _ q6 _ _ _ _ _ q68 (@RankCircuits.Cash.Proof.normNat ℝ q6 10) q69
     have q71 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q66 rfl
     have q72 := @RankCircuits.Cash.Proof.powDouble _ q6 _ _ _ _ q70 q71
     have q73 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q66 rfl
     have q74 := @RankCircuits.Cash.Proof.invConst _ q6 _ _ _ q72 q73
     have q75 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q66 rfl
     have q76 := @RankCircuits.Cash.Proof.normMul _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q74 q75
     let q77 := RankCircuits.Cash.Proof.pre C.q (nat_lit 1) RankCircuits.Cash.Proof.eps
     have q78 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q79 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 C.q) q78
     have q80 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q77)
     have q81 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (Eq.trans q64 q76) q79 q80
     have q82 := @RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ q81 (And.left (And.right (And.right t)))
     have q83 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1000000, 0, 0⟩) rfl
     have q84 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
     have q85 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q77) rfl
     have q86 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q77)
     have q87 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q84 q85 q86
     have q88 := @RankCircuits.Cash.Proof.hmul _ q6 _ _ _ _ _ q82 q83 q87
     let q89 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q77
     have q90 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 C.q) q41 (@RankCircuits.Cash.Proof.aj ℝ q6 q89 q42)
     have q91 := @RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ q90 (And.left (And.right t))
     have q92 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q77) rfl
     have q93 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q37) rfl
     have q94 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q77) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q37)
     have q95 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q92 q93 q94
     have q96 := @RankCircuits.Cash.Proof.hmul _ q6 _ _ _ _ _ q91 q83 q95
     have q97 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q26
     have q98 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 C.δ) q97 (@RankCircuits.Cash.Proof.azr ℝ q6 q46)
     have q99 := @RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.gt _ _ _ q98 (And.left t)
     have q100 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨999999, 0, 0⟩) rfl
     have q101 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨999999, 0, 0⟩) (⟨999999, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q37) rfl
     have q102 := @RankCircuits.Cash.Proof.hmul _ q6 _ _ _ _ _ q99 q100 q101
     have q103 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q37 (⟨0, 1000000, 0⟩) (⟨999999, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q104 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q77) q42
     have q105 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ q103 q104
     have q106 := @RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q96 q102 q105
     have q107 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q77 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
     have q108 := @RankCircuits.Cash.Proof.right0 _ q6 _ _ _ _ _ q107 (@RankCircuits.Cash.Proof.azl ℝ q6 q42)
     have q109 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ q108 q43
     have q110 := @RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q88 q106 q109
     let q111 := RankCircuits.Cash.Proof.pre h (nat_lit 1) RankCircuits.Cash.Proof.eps
     let q112 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q111
     have q113 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 h) q97 (@RankCircuits.Cash.Proof.azr ℝ q6 q112)
     have q114 := @RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.gt _ _ _ q113 (And.left (And.right (And.right (And.right t))))
     have q115 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q111) rfl
     have q116 := @RankCircuits.Cash.Proof.preL _ q6 C.δ _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q111)
     have q117 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q116 rfl
     let q118 := RankCircuits.Cash.Proof.pre C.δ (nat_lit 1) q111
     let q119 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q118
     have q120 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q115 q117 (@RankCircuits.Cash.Proof.ajs ℝ q6 q112 q119)
     have q121 := @RankCircuits.Cash.Proof.hmul _ q6 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q110 q114 q120
     have q122 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q118) rfl
     have q123 := @RankCircuits.Cash.Proof.mulR ℝ q6 q119 q112 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q119 q112 (RankCircuits.Cash.Proof.node q119 q112) q122 q115 (@RankCircuits.Cash.Proof.aj ℝ q6 q119 q112)
     have q124 := @RankCircuits.Cash.Proof.preB _ q6 C.δ _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q111)
     have q125 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q124 rfl
     let q126 := RankCircuits.Cash.Proof.pre C.δ (nat_lit 2) q111
     let q127 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q126
     have q128 := @RankCircuits.Cash.Proof.mulR _ q6 _ _ _ _ _ _ q125 q117 (@RankCircuits.Cash.Proof.ajs ℝ q6 q127 q119)
     have q129 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q118 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     have q130 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q118) (RankCircuits.Cash.Proof.node q127 q112)
     have q131 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q129 (@RankCircuits.Cash.Proof.ajs ℝ q6 q112 q127) q130
     have q132 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q123 q128 q131
     have q133 := @RankCircuits.Cash.Proof.hmul _ q6 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q110 q121 q132
     have q134 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨3, 0, 1⟩) rfl
     have q135 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 2, 0⟩) (⟨3, 0, 1⟩) (⟨0, 3, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q118) rfl
     have q136 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) (⟨3, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q126) rfl
     have q137 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) (⟨3, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q111) rfl
     let q138 := RankCircuits.Cash.Proof.leaf { p := nat_lit 3, n := nat_lit 0, d := nat_lit 1 } q126
     have q139 := @RankCircuits.Cash.Proof.aj ℝ q6 q138 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 1⟩ q111)
     have q140 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q136 q137 q139
     have q141 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ q118) (RankCircuits.Cash.Proof.node q138 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 1⟩ q111))
     have q142 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q135 q140 q141
     have q143 := @RankCircuits.Cash.Proof.hmul _ q6 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q133 q134 q142
     have q144 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q77) rfl
     have q145 := @RankCircuits.Cash.Proof.normMul _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 2) (@RankCircuits.Cash.Proof.normAtom ℝ q6 C.q) q144
     have q146 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q77 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q147 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ q145 q146
     let q148 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q13
     let q149 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q77
     have q150 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q3) q147 (@RankCircuits.Cash.Proof.aj ℝ q6 q148 q149)
     have q152 := @RankCircuits.Cash.Rules.div_rule ℝ q6 ((1 - C.δ) * h) 2
     have q153 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q66 rfl
     have q154 := @RankCircuits.Cash.Proof.invConst _ q6 _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 2) q153
     have q155 := @RankCircuits.Cash.Proof.normMul _ q6 _ _ _ _ _ q44 (@RankCircuits.Cash.Proof.normAtom ℝ q6 h) q120
     have q156 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q118) rfl
     have q157 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q111) rfl
     let q158 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q118
     let q159 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q111
     have q160 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q156 q157 (@RankCircuits.Cash.Proof.aj ℝ q6 q158 q159)
     have q161 := @RankCircuits.Cash.Proof.normMul _ q6 _ _ _ _ _ q155 q154 q160
     have q162 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q163 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q53
     have q164 := @RankCircuits.Cash.Proof.normNeg ℝ q6 (|q52|) q54 q163 (@RankCircuits.Cash.Proof.normAtom ℝ q6 (|q52|)) q162
     have q165 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q163 q158) q159
     have q166 := @RankCircuits.Cash.Proof.left0 _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q158 q163) q165
     have q167 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (Eq.trans q152 q161) q164 q166
     have q168 := @RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ q167 (cuff_vert hp)
     let q169 := RankCircuits.Cash.Proof.node q148 q158
     have q170 := @RankCircuits.Cash.Proof.right1 _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q148 q158) (@RankCircuits.Cash.Proof.aj ℝ q6 q163 q169)
     have q171 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q163 q169) (RankCircuits.Cash.Proof.node q149 q159)
     have q172 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q170 (@RankCircuits.Cash.Proof.aj ℝ q6 q149 q159) q171
     have q174 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q118 (⟨0, 3, 0⟩) (⟨0, 1, 1⟩) (⟨0, 7, 1⟩) rfl
     let q175 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 7, d := nat_lit 1 } q118
     have q176 := @RankCircuits.Cash.Proof.right1 _ q6 _ _ _ _ _ q174 (@RankCircuits.Cash.Proof.aj ℝ q6 q148 q175)
     let q177 := RankCircuits.Cash.Proof.node q148 q175
     have q178 := @RankCircuits.Cash.Proof.right1 _ q6 _ _ _ _ _ q176 (@RankCircuits.Cash.Proof.aj ℝ q6 q163 q177)
     have q179 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q111 (⟨3, 0, 1⟩) (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) rfl
     let q180 := RankCircuits.Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q111
     have q181 := @RankCircuits.Cash.Proof.right1 _ q6 _ _ _ _ _ q179 (@RankCircuits.Cash.Proof.aj ℝ q6 q149 q180)
     let q182 := RankCircuits.Cash.Proof.node q149 q180
     have q183 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ q181 (@RankCircuits.Cash.Proof.aj ℝ q6 q138 q182)
     have q184 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q163 q177) (RankCircuits.Cash.Proof.node q138 q182)
     have q185 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q178 q183 q184
     have q187 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q188 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ q162 q187
     let q189 := RankCircuits.Cash.Proof.node q29 q177
     have q190 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q189
     have q191 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q188 (@RankCircuits.Cash.Proof.aj ℝ q6 q29 q177) q190
     let q192 := RankCircuits.Cash.Proof.node q42 q180
     have q193 := @RankCircuits.Cash.Proof.right1 _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q42 q180) (@RankCircuits.Cash.Proof.aj ℝ q6 q149 q192)
     let q194 := RankCircuits.Cash.Proof.node q149 q192
     have q195 := @RankCircuits.Cash.Proof.right1 _ q6 _ _ _ _ _ q193 (@RankCircuits.Cash.Proof.aj ℝ q6 q138 q194)
     have q196 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q189) (RankCircuits.Cash.Proof.node q138 q194)
     have q197 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q191 q195 q196
     have q199 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q124 rfl
     have q200 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q116 rfl
     let q201 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q118
     have q202 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q126) q201
     have q203 := @RankCircuits.Cash.Proof.mulR _ q6 _ _ _ _ _ _ q199 q200 q202
     have q204 := @RankCircuits.Cash.Proof.hmul _ q6 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q99 q121 q203
     have q205 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) (⟨3, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q118) rfl
     have q206 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q126) rfl
     let q207 := RankCircuits.Cash.Proof.leaf { p := nat_lit 3, n := nat_lit 0, d := nat_lit 1 } q118
     let q208 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 3, d := nat_lit 1 } q126
     have q209 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q205 q206 (@RankCircuits.Cash.Proof.aj ℝ q6 q207 q208)
     have q210 := @RankCircuits.Cash.Proof.hmul _ q6 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q204 q134 q209
     have q211 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q111 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q212 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 h) q211
     let q213 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q111
     have q214 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 C.q) q212 (@RankCircuits.Cash.Proof.aj ℝ q6 q89 q213)
     have q215 := @RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ q214 (And.right (And.right (And.right (And.right t))))
     have q216 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl
     have q217 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q77) rfl
     have q218 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q111) rfl
     let q219 := RankCircuits.Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q77
     let q220 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q111
     have q221 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q217 q218 (@RankCircuits.Cash.Proof.aj ℝ q6 q219 q220)
     have q222 := @RankCircuits.Cash.Proof.hmul _ q6 _ _ _ _ _ q215 q216 q221
     have q223 := @RankCircuits.Cash.Proof.hmul _ q6 _ _ _ _ _ q99 q114 q200
     have q224 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q118) rfl
     let q225 := RankCircuits.Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q118
     have q226 := @RankCircuits.Cash.Proof.hmul ℝ q6 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt q201 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q225 q223 q216 q224
     have q227 := @RankCircuits.Cash.Proof.hadd _ q6 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q99 q226 (@RankCircuits.Cash.Proof.ajs ℝ q6 q46 q225)
     let q228 := RankCircuits.Cash.Proof.node q46 q220
     have q229 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q220 q46) (@RankCircuits.Cash.Proof.aj ℝ q6 q219 q228)
     let q230 := RankCircuits.Cash.Proof.node q219 q228
     have q231 := @RankCircuits.Cash.Proof.right1 _ q6 _ _ _ _ _ q229 (@RankCircuits.Cash.Proof.aj ℝ q6 q225 q230)
     have q232 := @RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q222 q227 q231
     have q233 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q118 (⟨3, 0, 1⟩) (⟨2, 0, 0⟩) (⟨7, 0, 1⟩) rfl
     have q234 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨7, 0, 1⟩ q118) (RankCircuits.Cash.Proof.node q208 q230)
     have q235 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q233 (@RankCircuits.Cash.Proof.aj ℝ q6 q208 q230) q234
     have q236 := @RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q210 q232 q235
     have q237 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q118 (⟨0, 7, 1⟩) (⟨7, 0, 1⟩) rfl
     have q238 := @RankCircuits.Cash.Proof.left1 ℝ q6 q148 q175 (RankCircuits.Cash.Proof.leaf ⟨7, 0, 1⟩ q118) RankCircuits.Cash.Proof.z q148 q237 (@RankCircuits.Cash.Proof.azr ℝ q6 q148)
     have q239 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ q238 (@RankCircuits.Cash.Proof.aj ℝ q6 q29 q148)
     let q240 := RankCircuits.Cash.Proof.node q29 q148
     have q241 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q240
     have q242 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ q239 q241
     have q243 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q126 (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
     have q244 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q77 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q245 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q111 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q246 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q38 q245 q26
     have q247 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q244 q246 q26
     have q248 := @RankCircuits.Cash.Proof.both ℝ q6 q138 q194 q208 q230 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q243 q247 q26
     have q249 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q240)
     have q250 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q242 q248 q249
     have q252 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q253 := @RankCircuits.Cash.Proof.both ℝ q6 q10 q16 q29 q148 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q25 q252 q26
     have q254 := @RankCircuits.Cash.Proof.both ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q17 (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q240 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q24 q253 q26
     have q258 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q259 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q7 q258 q26
     have q260 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q259 q38 q26
     have q261 := @RankCircuits.Cash.Proof.normNeg _ q6 _ _ _ q51 q260
     have q262 := @RankCircuits.Cash.Proof.ajs ℝ q6 q54 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     let q263 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q54
     have q264 := @RankCircuits.Cash.Proof.right0 _ q6 _ _ _ _ _ q262 (@RankCircuits.Cash.Proof.aj ℝ q6 q263 q10)
     have q265 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q263 q10) q46
     have q266 := @RankCircuits.Cash.Proof.right0 _ q6 _ _ _ _ _ q264 q265
     have q267 := @RankCircuits.Cash.Proof.normSub _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 (|q52|)) q261 q266
     have q268 := @RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.ge _ _ _ q267 (And.left (And.right q61))
     have q269 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl
     have q270 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q118) rfl
     have q271 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q126) rfl
     let q272 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 1 } q126
     have q273 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q271 q157 (@RankCircuits.Cash.Proof.aj ℝ q6 q272 q159)
     have q274 := @RankCircuits.Cash.Proof.aj ℝ q6 q119 (RankCircuits.Cash.Proof.node q272 q159)
     have q275 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q270 q273 q274
     have q276 := @RankCircuits.Cash.Proof.hmul _ q6 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q133 q269 q275
     have q277 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q118 (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨0, 3, 1⟩) rfl
     let q278 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 3, d := nat_lit 1 } q118
     have q279 := @RankCircuits.Cash.Proof.right1 _ q6 _ _ _ _ _ q277 (@RankCircuits.Cash.Proof.aj ℝ q6 q148 q278)
     let q280 := RankCircuits.Cash.Proof.node q148 q278
     have q281 := @RankCircuits.Cash.Proof.right1 _ q6 _ _ _ _ _ q279 (@RankCircuits.Cash.Proof.aj ℝ q6 q163 q280)
     have q282 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q111 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
     have q283 := @RankCircuits.Cash.Proof.right1 _ q6 _ _ _ _ _ q282 (@RankCircuits.Cash.Proof.aj ℝ q6 q149 q112)
     let q284 := RankCircuits.Cash.Proof.node q149 q112
     have q285 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ q283 (@RankCircuits.Cash.Proof.aj ℝ q6 q272 q284)
     have q286 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q163 q280) (RankCircuits.Cash.Proof.node q272 q284)
     have q287 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q281 q285 q286
     have q289 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q290 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ q162 q289
     let q291 := RankCircuits.Cash.Proof.node q10 q280
     have q292 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q291
     have q293 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q290 (@RankCircuits.Cash.Proof.aj ℝ q6 q10 q280) q292
     let q294 := RankCircuits.Cash.Proof.node q46 q112
     have q295 := @RankCircuits.Cash.Proof.right1 _ q6 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q46 q112) (@RankCircuits.Cash.Proof.aj ℝ q6 q149 q294)
     let q296 := RankCircuits.Cash.Proof.node q149 q294
     have q297 := @RankCircuits.Cash.Proof.right1 _ q6 _ _ _ _ _ q295 (@RankCircuits.Cash.Proof.aj ℝ q6 q272 q296)
     have q298 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q291) (RankCircuits.Cash.Proof.node q272 q296)
     have q299 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q293 q297 q298
     have q301 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.node q89 q42) q201
     have q302 := @RankCircuits.Cash.Proof.hadd _ q6 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q91 q223 q301
     have q303 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q77 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     let q304 := RankCircuits.Cash.Proof.node q42 q213
     have q305 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q303 (@RankCircuits.Cash.Proof.ajs ℝ q6 q213 q42) (@RankCircuits.Cash.Proof.aj ℝ q6 q219 q304)
     let q306 := RankCircuits.Cash.Proof.node q219 q304
     have q307 := @RankCircuits.Cash.Proof.right1 _ q6 _ _ _ _ _ q305 (@RankCircuits.Cash.Proof.aj ℝ q6 q201 q306)
     have q308 := @RankCircuits.Cash.Proof.hadd _ q6 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q215 q302 q307
     have q309 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q118) rfl
     have q310 := @RankCircuits.Cash.Proof.mLeaf _ q6 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q126) rfl
     let q311 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 1 } q126
     have q312 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q118) q311
     have q313 := @RankCircuits.Cash.Proof.mulL _ q6 _ _ _ _ _ _ q309 q310 q312
     have q314 := @RankCircuits.Cash.Proof.hmul _ q6 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q204 q269 q313
     have q315 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q118 (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) rfl
     have q316 := @RankCircuits.Cash.Proof.aj ℝ q6 q207 (RankCircuits.Cash.Proof.node q311 q306)
     have q317 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q315 (@RankCircuits.Cash.Proof.aj ℝ q6 q311 q306) q316
     have q318 := @RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q314 q308 q317
     have q319 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q118 (⟨0, 3, 1⟩) (⟨3, 0, 1⟩) rfl
     have q320 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ q319 (@RankCircuits.Cash.Proof.azr ℝ q6 q148)
     let q321 := RankCircuits.Cash.Proof.node q10 q148
     have q322 := @RankCircuits.Cash.Proof.left1 ℝ q6 q10 q280 q207 q148 q321 q320 (@RankCircuits.Cash.Proof.aj ℝ q6 q10 q148)
     have q323 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q321
     have q324 := @RankCircuits.Cash.Proof.left1 _ q6 _ _ _ _ _ q322 q323
     have q325 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q126 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q326 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q40 q211 q26
     have q327 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q244 q326 q26
     have q328 := @RankCircuits.Cash.Proof.both ℝ q6 q272 q296 q311 q306 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q325 q327 q26
     have q329 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q321)
     have q330 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q324 q328 q329
     have q332 := @RankCircuits.Cash.Proof.both _ q6 _ _ _ _ _ _ _ q258 q252 q26
     have q333 := @RankCircuits.Cash.Proof.both ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q29 q16) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q321 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q7 q332 q26
     have q335 := fun (q1 : ¬q3 ≤ 2 * C.q) => have q151 := (@RankCircuits.Cash.Proof.certify _ q6 RankCircuits.Cash.Proof.Kind.gt _ _ _ q150 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
       have q173 := (@RankCircuits.Cash.Proof.hadd _ q6 _ _ _ _ _ q151 q168 q172 :); have q186 := (@RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q143 q173 q185 :);
       have q198 := (@RankCircuits.Cash.Proof.hadd _ q6 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q62 q186 q197 :);
       have q251 := (@RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q198 q236 q250 :); have q256 := (fun (q36 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq
       (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q17)) => have q255 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q36 q251 q254 :);
       (RankCircuits.Cash.Proof.hfalse q255 :) :); have q257 := (Or.resolve_left (Or.imp q22 q34 (And.right (And.right q35))) q256 :);
       have q288 := (@RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q276 q173 q287 :);
       have q300 := (@RankCircuits.Cash.Proof.hadd _ q6 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q268 q288 q299 :);
       have q331 := (@RankCircuits.Cash.Proof.hadd _ q6 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q300 q318 q330 :);
       have q334 := (@RankCircuits.Cash.Proof.hadd _ q6 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q257 q331 q333 :); (@RankCircuits.Cash.Proof.hfalse _ q6 q334 :)
     exact Classical.byContradiction q335)
  · intro _ p hp
    simp [χ,tint]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := 1 - C.δ
     let q3 := C.δ⁻¹ * p none - q2 / C.δ
     let q4 := |q3|
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q7 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q8 := RankCircuits.Cash.Proof.pre C.δ 1 RankCircuits.Cash.Proof.eps
     have q9 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q10 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
     have q11 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q7 q9 q10
     have q12 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q11
     have q13 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 (p none)) q12 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q15 := RankCircuits.Cash.Proof.pre (p none) 1 RankCircuits.Cash.Proof.eps
     have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q18 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q16 q17 q10
     have q19 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q14 q18 q10
     let q20 := p none - q2
     let q21 := RankCircuits.Cash.Proof.pre |q20| 1 RankCircuits.Cash.Proof.eps
     let q22 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21
     let q23 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8
     let q24 := RankCircuits.Cash.Proof.node q23 q22
     have q25 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q15) q24
     have q26 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q22 q23) q25
     have q27 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q15) q24)
     have q28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 (|q20|)) (RankCircuits.Cash.Proof.normNeg _ _ _ q13 q19) (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q26 q27)
     have q29 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q6 q20)
     have q30 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q28 (And.left q29)
     let q32 := C.δ⁻¹
     have q34 := fun (q31 : 0 < q32) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q32 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q32)
       (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q10) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q31
     have q36 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 C.δ) q17
     have q37 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q36 (@RankCircuits.Cash.Proof.azl ℝ q6 q23)
     have q39 := fun (q35 : C.δ ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q37 q35
     have q40 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q6 C.δ)
     have q42 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q10
     have q43 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
     have q44 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 C.δ) q42 q43
     have q45 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q44 (And.left t)
     have q47 := fun (q41 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q23) => have q46 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q41 q45 q9 :); (RankCircuits.Cash.Proof.hfalse q46 :)
     have q48 := Or.resolve_right (Or.imp q34 q39 (And.left (And.right q40))) q47
     let q49 := RankCircuits.Cash.Proof.pre q32 1 RankCircuits.Cash.Proof.eps
     have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q49) rfl
     have q51 := RankCircuits.Cash.Proof.preL C.δ _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q49)
     have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q51 rfl
     have q53 := @RankCircuits.Cash.Proof.preR ℝ _ q32 q21 RankCircuits.Cash.Proof.eps q21 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q21)
     have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 (@Eq.refl Bool true)
     let q55 := RankCircuits.Cash.Proof.pre C.δ 1 q49
     let q56 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q55
     let q57 := RankCircuits.Cash.Proof.pre q32 1 q21
     let q58 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q57
     have q59 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q52 q54 (@RankCircuits.Cash.Proof.ajs ℝ q6 q56 q58)
     have q60 := RankCircuits.Cash.Proof.preR q32 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q15)
     have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q60 rfl
     let q62 := RankCircuits.Cash.Proof.pre q32 1 q15
     let q63 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q62
     have q64 := @RankCircuits.Cash.Proof.ajs ℝ q6 q63 (RankCircuits.Cash.Proof.node q58 q56)
     have q65 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q61 q59 q64
     have q66 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q50 q65 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q67 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q30 q48 q66
     have q70 := fun (q68 : C.δ = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q37 q68
     have q72 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q56
     have q73 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
     let q75 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q55
     have q76 := @RankCircuits.Cash.Proof.normMul ℝ _ C.δ q32 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q49) q75 (@RankCircuits.Cash.Proof.normAtom ℝ q6 C.δ)
       (@RankCircuits.Cash.Proof.normAtom ℝ q6 q32) q74
     have q77 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) (RankCircuits.Cash.Proof.normNeg _ _ _ q76 q73) q72
     have q79 := fun (q71 : C.δ * q32 = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q77 q71
     have q80 := Or.imp q70 q79 (And.right (And.right (And.right q40)))
     have q83 := fun (q81 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q23) => have q82 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q81 q45 q9 :); (RankCircuits.Cash.Proof.hfalse q82 :)
     let q84 := RankCircuits.Cash.Proof.pre h 1 RankCircuits.Cash.Proof.eps
     have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q84) rfl
     let q86 := RankCircuits.Cash.Proof.pre C.δ 1 q84
     have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q86) rfl
     have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q21) (@Eq.refl Bool true)
     let q89 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q86
     let q90 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q21
     have q91 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q87 q88 (@RankCircuits.Cash.Proof.aj ℝ q6 q89 q90)
     have q92 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q84) (RankCircuits.Cash.Proof.node q89 q90)
     have q93 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q85 q91 q92
     have q94 := RankCircuits.Cash.Proof.preL q32 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q84)
     have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB C.δ _ _ _ 1 1 q94) rfl
     have q96 := RankCircuits.Cash.Proof.preL q32 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q21)
     have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preL C.δ _ _ _ 1 q96) (@Eq.refl Bool true)
     let q98 := RankCircuits.Cash.Proof.pre q32 1 q84
     let q99 := RankCircuits.Cash.Proof.pre C.δ 2 q98
     let q100 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q99
     let q101 := RankCircuits.Cash.Proof.pre C.δ 1 q57
     let q102 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q101
     have q103 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q95 q97 (@RankCircuits.Cash.Proof.aj ℝ q6 q100 q102)
     have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL C.δ _ _ _ 1 q94) rfl
     let q105 := RankCircuits.Cash.Proof.pre C.δ 1 q98
     let q106 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q105
     let q107 := RankCircuits.Cash.Proof.node q100 q102
     have q108 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q104 q103 (@RankCircuits.Cash.Proof.ajs ℝ q6 q106 q107)
     have q109 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q93 q108 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q107 q106 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q100 q102 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q102)
       (@RankCircuits.Cash.Proof.aj ℝ _ q100 _)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q106) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q110 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q80 q83) q109
     have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q99) (@Eq.refl Bool true)
     have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q101) (@Eq.refl Bool true)
     have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q84) rfl
     let q114 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q101
     let q115 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q84
     have q116 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q112 q113 (@RankCircuits.Cash.Proof.aj ℝ q6 q114 q115)
     have q117 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q99) (RankCircuits.Cash.Proof.node q114 q115)
     have q118 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q111 q116 q117
     have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q105) (@Eq.refl Bool true)
     have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q86) rfl
     have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q21) rfl
     let q122 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q86
     have q123 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q120 q121 (@RankCircuits.Cash.Proof.aj ℝ q6 q122 q22)
     let q124 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q105
     let q125 := RankCircuits.Cash.Proof.node q122 q22
     have q126 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q119 q123 (@RankCircuits.Cash.Proof.aj ℝ q6 q124 q125)
     have q127 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q118 q126 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q129 := |q3|
     have q130 := RankCircuits.Cash.Proof.preL q32 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q15)
     have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q130 rfl
     have q132 := RankCircuits.Cash.Proof.invOther _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 C.δ) (@RankCircuits.Cash.Proof.normAtom ℝ q6 C.δ) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q32)
     have q133 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q132 (@RankCircuits.Cash.Proof.normAtom ℝ q6 (p none)) q131
     have q134 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 q2 C.δ) (@RankCircuits.Cash.Proof.normMul ℝ _ q2 q32 _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ q23 _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q36
       (@RankCircuits.Cash.Proof.aj ℝ _ _ q23)) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q32) (@RankCircuits.Cash.Proof.mulL ℝ _ _ q23 _ _ q56 _ q50 q52 (@RankCircuits.Cash.Proof.aj ℝ _ _ q56)))
     have q135 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q136 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q137 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q49
     have q138 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q49) q56 q137 q75 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q135 q136 q10
     have q139 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q133 (RankCircuits.Cash.Proof.normNeg _ _ _ q134 q138) (@RankCircuits.Cash.Proof.right1 ℝ _ q137 q75 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q75)
       (@RankCircuits.Cash.Proof.aj ℝ _ q137 _))
     let q140 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
     have q141 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q140 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q142 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q141
     let q143 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q62
     let q144 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q140
     let q145 := RankCircuits.Cash.Proof.node q143 q144
     have q146 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q143 q144) (@RankCircuits.Cash.Proof.aj ℝ q6 q75 q145)
     have q147 := @RankCircuits.Cash.Proof.aj ℝ q6 q137 (RankCircuits.Cash.Proof.node q75 q145)
     have q148 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q146 q147
     have q149 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q139 q142 q148
     have q151 := fun (q128 : q129 = q3) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q149 q128
     have q153 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q154 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q155 := @RankCircuits.Cash.Proof.both ℝ _ q75 q143 q56 q63 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q73 q154 q10
     have q156 := @RankCircuits.Cash.Proof.both ℝ _ q137 (RankCircuits.Cash.Proof.node q75 q143) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q49)
       (RankCircuits.Cash.Proof.node q56 q63) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q153 q155 q10
     have q157 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q139 q156) q142 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q144 _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q56 q63 q144 _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ q63 q144) (@RankCircuits.Cash.Proof.aj ℝ _ q56 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q159 := fun (q152 : q129 = -q3) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q157 q152
     have q160 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q6 q3)
     have q162 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q163 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
     have q164 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 10)
     have q165 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
     have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q165 rfl
     have q167 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q164 q166
     have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q165 rfl
     have q169 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q167 (@RankCircuits.Cash.Proof.normNat ℝ q6 10) q168
     have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q165 rfl
     have q171 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q169 q170
     have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q165 rfl
     have q173 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q165 rfl
     have q174 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) (RankCircuits.Cash.Proof.invConst _ _ _ q171 q172) q173
     let q175 := RankCircuits.Cash.Proof.pre C.q 1 RankCircuits.Cash.Proof.eps
     have q176 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q175 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q177 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 C.q) q176
     have q178 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q175)
     have q179 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q163 q174) q177 q178
     have q180 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q179 (And.left (And.right (And.right t)))
     have q181 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1000000, 0, 0⟩) rfl
     have q182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q165 rfl
     have q183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q175) rfl
     have q184 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q175)
     have q185 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q182 q183 q184
     have q186 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q180 q181 q185
     have q187 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ q23 _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 C.q) q36 (@RankCircuits.Cash.Proof.aj ℝ _ _ q23)) (And.left
       (And.right t))
     have q188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q175) rfl
     have q189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q8) rfl
     have q190 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q175) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q8)
     have q191 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q188 q189 q190
     have q192 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q187 q181 q191
     have q193 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨999999, 0, 0⟩) rfl
     have q194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999999, 0, 0⟩) (⟨999999, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q8) rfl
     have q195 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q45 q193 q194
     have q196 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q192 q195 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ q23 _ (@RankCircuits.Cash.Proof.aLeaf ℝ _ q8 _ _ _
       (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q23))
     have q197 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q186 q196 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ q23 _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ q23 _ _ q23
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q175 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ q6 q23)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q23))
     have q198 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q197 q48 (@RankCircuits.Cash.Proof.mulL ℝ _ _ q23 _ _ q56 _ q50 q52 (@RankCircuits.Cash.Proof.aj ℝ _ _ q56))
     have q199 := @RankCircuits.Cash.Rules.div_rule ℝ q6 (q2 * h) 2
     have q200 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q23
     have q201 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q36 q200
     have q202 := RankCircuits.Cash.Proof.preL C.δ _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q84)
     have q203 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q202 rfl
     have q204 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q84) q89
     have q205 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q85 q203 q204
     have q206 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q201 (@RankCircuits.Cash.Proof.normAtom ℝ q6 h) q205
     have q207 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q165 rfl
     have q208 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 2) q207
     have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q84) rfl
     have q210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q86) rfl
     have q211 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q209 q210 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q212 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q206 q208 q211
     have q213 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q214 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q21
     have q215 := @RankCircuits.Cash.Proof.normNeg ℝ _ (|q20|) q22 q214 (@RankCircuits.Cash.Proof.normAtom ℝ q6 (|q20|)) q213
     let q216 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q86
     let q217 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q84
     have q218 := @RankCircuits.Cash.Proof.aj ℝ q6 q217 (RankCircuits.Cash.Proof.node q216 q214)
     have q219 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q216 q214) q218
     have q220 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q199 q212) q215 q219
     have q221 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q220 (cuff_vert hp)
     have q222 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl
     have q223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q84) rfl
     have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q86) rfl
     have q225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q21) rfl
     have q226 := @RankCircuits.Cash.Proof.mulL ℝ _ q216 q214 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q89 q90 (RankCircuits.Cash.Proof.node q89 q90) q224 q225 (@RankCircuits.Cash.Proof.aj ℝ q6 q89 q90)
     have q227 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q223 q226 q92
     have q228 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q221 q222 q227
     have q229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 rfl
     have q230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preR C.δ _ _ _ 1 q94) rfl
     have q231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q96 rfl
     let q232 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q57
     have q233 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q230 q231 (@RankCircuits.Cash.Proof.aj ℝ q6 q106 q232)
     let q234 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q98
     have q235 := @RankCircuits.Cash.Proof.aj ℝ q6 q234 (RankCircuits.Cash.Proof.node q106 q232)
     have q236 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q229 q233 q235
     have q237 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q105 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     let q238 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q105
     have q239 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q237 (@RankCircuits.Cash.Proof.aj ℝ q6 q238 q232)
     have q240 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q107 q234) (RankCircuits.Cash.Proof.node q238 q232)
     have q241 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q234 q107) q239 q240
     have q242 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q236 q108 q241
     have q243 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q198 q228 q242
     have q244 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl
     have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q98) rfl
     have q246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q99) rfl
     have q247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q101) rfl
     let q248 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q99
     let q249 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q101
     have q250 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q246 q247 (@RankCircuits.Cash.Proof.aj ℝ q6 q248 q249)
     let q251 := RankCircuits.Cash.Proof.node q248 q249
     let q252 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q98
     have q253 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q250 q245 (@RankCircuits.Cash.Proof.aj ℝ q6 q251 q252)
     have q254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q105) rfl
     have q255 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q57) (@Eq.refl Bool true)
     let q256 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q57
     have q257 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q254 q255 (@RankCircuits.Cash.Proof.aj ℝ q6 q106 q256)
     have q258 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q251 q252) (RankCircuits.Cash.Proof.node q106 q256)
     have q259 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q253 q257 q258
     have q260 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q243 q244 q259
     have q261 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q99 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q262 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q101 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q263 := @RankCircuits.Cash.Proof.left0 ℝ _ q114 q115 q249 RankCircuits.Cash.Proof.z q115 q262 (@RankCircuits.Cash.Proof.azl ℝ q6 q115)
     have q264 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q99) (RankCircuits.Cash.Proof.node q114 q115) q248 q249 RankCircuits.Cash.Proof.z q115 q115 q261 q263 (@RankCircuits.Cash.Proof.azl ℝ q6 q115)
     have q265 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q264 (@RankCircuits.Cash.Proof.aj ℝ q6 q115 q252)
     have q266 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q105 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
     let q267 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q105
     have q268 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q266 (@RankCircuits.Cash.Proof.aj ℝ q6 q267 q256)
     let q269 := RankCircuits.Cash.Proof.node q267 q256
     have q270 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q268 (@RankCircuits.Cash.Proof.aj ℝ q6 q269 q125)
     have q271 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q115 q252) (RankCircuits.Cash.Proof.node q269 q125)
     have q272 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q265 q270 q271
     have q273 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q110 q127) q260 q272
     have q274 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q134 (@RankCircuits.Cash.Proof.normAtom ℝ q6 h) (@RankCircuits.Cash.Proof.mulL ℝ _ _ q56 _ q234 q106 _ q229 q104 (@RankCircuits.Cash.Proof.aj ℝ _ q234 q106))
     have q275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q105) rfl
     have q276 := @RankCircuits.Cash.Proof.mulL ℝ _ q234 q106 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) q252 q267 (RankCircuits.Cash.Proof.node q252 q267) q245 q275 (@RankCircuits.Cash.Proof.aj ℝ q6 q252 q267)
     have q277 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q274 q208 q276
     have q278 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ _) q277
     have q279 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q98 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q280 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q105 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     let q281 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q98
     have q282 := @RankCircuits.Cash.Proof.both ℝ _ q252 q267 q281 q124 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q279 q280 q10
     have q283 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q278 q282) (@RankCircuits.Cash.Proof.right1 ℝ _ q281 q124 _ _ _
       (@RankCircuits.Cash.Proof.ajs ℝ _ _ q124) (@RankCircuits.Cash.Proof.aj ℝ _ q281 _))
     have q285 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q286 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q285 q9 q10
     have q287 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q7 q286 q10
     have q288 := RankCircuits.Cash.Proof.normNeg _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q13 q19) q287
     have q289 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 (|q20|)) q288 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q22 _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q22 _ _
       (@RankCircuits.Cash.Proof.ajs ℝ _ q22 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q290 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q289 (And.left (And.right q29))
     have q291 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q49) rfl
     have q292 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
     have q293 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q74 q54 (@RankCircuits.Cash.Proof.ajs ℝ q6 q75 q58)
     let q294 := RankCircuits.Cash.Proof.node q58 q75
     have q295 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q292 q293 (@RankCircuits.Cash.Proof.ajs ℝ q6 q143 q294)
     have q296 := @RankCircuits.Cash.Proof.aj ℝ q6 q137 (RankCircuits.Cash.Proof.node q294 q143)
     have q297 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q291 q295 q296
     have q298 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q290 q48 q297
     let q300 := RankCircuits.Cash.Proof.node q281 q137
     let q301 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q140
     let q302 := RankCircuits.Cash.Proof.node q216 q143
     let q303 := RankCircuits.Cash.Proof.node q301 q214
     have q304 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q143 q216) (@RankCircuits.Cash.Proof.aj ℝ q6 q301 q214) (@RankCircuits.Cash.Proof.aj ℝ q6 q302 q303)
     let q305 := RankCircuits.Cash.Proof.node q124 q294
     let q306 := RankCircuits.Cash.Proof.node q302 q303
     have q307 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q304 (@RankCircuits.Cash.Proof.aj ℝ q6 q305 q306)
     have q308 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q217 q300) (RankCircuits.Cash.Proof.node q305 q306)
     have q309 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q300 q217) q307 q308
     have q311 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q84 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q312 := @RankCircuits.Cash.Proof.right0 ℝ _ q281 q137 q252 RankCircuits.Cash.Proof.z q137 q279 (@RankCircuits.Cash.Proof.azl ℝ q6 q137)
     have q313 := @RankCircuits.Cash.Proof.both ℝ _ q115 q252 q217 q300 RankCircuits.Cash.Proof.z q137 q137 q311 q312 (@RankCircuits.Cash.Proof.azl ℝ q6 q137)
     have q314 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q315 := @RankCircuits.Cash.Proof.right0 ℝ _ q58 q75 q256 RankCircuits.Cash.Proof.z q75 q314 (@RankCircuits.Cash.Proof.azl ℝ q6 q75)
     have q316 := @RankCircuits.Cash.Proof.both ℝ _ q267 q256 q124 q294 RankCircuits.Cash.Proof.z q75 q75 q280 q315 (@RankCircuits.Cash.Proof.azl ℝ q6 q75)
     have q317 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q86 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q318 := @RankCircuits.Cash.Proof.right0 ℝ _ q216 q143 q122 RankCircuits.Cash.Proof.z q143 q317 (@RankCircuits.Cash.Proof.azl ℝ q6 q143)
     have q319 := @RankCircuits.Cash.Proof.right1 ℝ _ q301 q214 q22 RankCircuits.Cash.Proof.z q301 q213 (@RankCircuits.Cash.Proof.azr ℝ q6 q301)
     let q320 := RankCircuits.Cash.Proof.node q143 q301
     have q321 := @RankCircuits.Cash.Proof.both ℝ _ q122 q22 q302 q303 q143 q301 q320 q318 q319 (@RankCircuits.Cash.Proof.aj ℝ q6 q143 q301)
     have q322 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q316 q321 (@RankCircuits.Cash.Proof.aj ℝ q6 q75 q320)
     have q323 := @RankCircuits.Cash.Proof.aj ℝ q6 q137 (RankCircuits.Cash.Proof.node q75 q320)
     have q324 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q313 q322 q323
     have q326 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q327 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q140 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q328 := @RankCircuits.Cash.Proof.both ℝ _ q63 q144 q143 q301 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q326 q327 q10
     have q329 := @RankCircuits.Cash.Proof.both ℝ _ q56 (RankCircuits.Cash.Proof.node q63 q144) q75 q320 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q136 q328 q10
     have q330 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q135 q329 q10
     let q334 := RankCircuits.Cash.Proof.node q252 q137
     have q335 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q137 q252) (@RankCircuits.Cash.Proof.aj ℝ q6 q251 q334)
     let q336 := RankCircuits.Cash.Proof.node q256 q75
     have q337 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q75 q256) (@RankCircuits.Cash.Proof.aj ℝ q6 q106 q336)
     let q338 := RankCircuits.Cash.Proof.node q106 q336
     have q339 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q337 (@RankCircuits.Cash.Proof.aj ℝ q6 q338 q145)
     have q340 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q251 q334) (RankCircuits.Cash.Proof.node q338 q145)
     have q341 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q335 q339 q340
     have q343 := @RankCircuits.Cash.Proof.right0 ℝ _ q251 q334 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q99) (RankCircuits.Cash.Proof.node q114 q115)) q115 (RankCircuits.Cash.Proof.node q115 q334) q264
       (@RankCircuits.Cash.Proof.aj ℝ q6 q115 q334)
     let q344 := RankCircuits.Cash.Proof.node q267 q336
     have q345 := @RankCircuits.Cash.Proof.right0 ℝ _ q106 q336 q124 q267 q344 q266 (@RankCircuits.Cash.Proof.aj ℝ q6 q267 q336)
     let q346 := RankCircuits.Cash.Proof.node q122 q143
     let q347 := RankCircuits.Cash.Proof.node q144 q22
     have q348 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q122 q143) (@RankCircuits.Cash.Proof.ajs ℝ q6 q22 q144) (@RankCircuits.Cash.Proof.aj ℝ q6 q346 q347)
     let q349 := RankCircuits.Cash.Proof.node q346 q347
     have q350 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q345 q348 (@RankCircuits.Cash.Proof.aj ℝ q6 q344 q349)
     have q351 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q115 q334) (RankCircuits.Cash.Proof.node q344 q349)
     have q352 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q343 q350 q351
     let q354 := RankCircuits.Cash.Proof.node q216 q303
     have q355 := @RankCircuits.Cash.Proof.right1 ℝ _ q216 q214 q301 q303 q354 (@RankCircuits.Cash.Proof.aj ℝ q6 q301 q214) (@RankCircuits.Cash.Proof.aj ℝ q6 q216 q303)
     have q356 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q355 (@RankCircuits.Cash.Proof.aj ℝ q6 q124 q354)
     have q357 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q217 q281) (RankCircuits.Cash.Proof.node q124 q354)
     have q358 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q281 q217) q356 q357
     have q360 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q279 (@RankCircuits.Cash.Proof.azl ℝ q6 q137)
     have q361 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q311 q360 (@RankCircuits.Cash.Proof.azl ℝ q6 q137)
     have q362 := @RankCircuits.Cash.Proof.left0 ℝ _ q267 q336 q124 RankCircuits.Cash.Proof.z q336 q280 (@RankCircuits.Cash.Proof.azl ℝ q6 q336)
     have q363 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q317 (@RankCircuits.Cash.Proof.azl ℝ q6 q143)
     have q364 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q327 q213 q10
     have q365 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q363 q364 (@RankCircuits.Cash.Proof.azr ℝ q6 q143)
     have q366 := @RankCircuits.Cash.Proof.both ℝ _ q344 q349 q124 q354 q336 q143 (RankCircuits.Cash.Proof.node q336 q143) q362 q365 (@RankCircuits.Cash.Proof.aj ℝ q6 q336 q143)
     have q367 := @RankCircuits.Cash.Proof.aj ℝ q6 q137 (RankCircuits.Cash.Proof.node q336 q143)
     have q368 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q361 q366 q367
     have q370 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q371 := @RankCircuits.Cash.Proof.both ℝ _ q58 q56 q256 q75 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q370 q136 q10
     have q372 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q58 q56) q63 q336 q143 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q371 q326 q10
     have q373 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q135 q372 q10
     have q375 := fun (q1 : ¬q4 ≤ q2 / C.δ * h / 2) => have q284 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q283 (@RankCircuits.Cash.Proof.negLE ℝ _ q4 _ q1) :);
       have q299 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q284 q298 (@RankCircuits.Cash.Proof.both ℝ _ q281 _ q137 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q281 q137)
       (@RankCircuits.Cash.Proof.both ℝ _ q124 _ q294 q143 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q124 q294) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q143) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
       have q310 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q299 q221 q309 :); have q325 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q273 q310 q324 :);
       have q332 := (fun (q161 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q49) (RankCircuits.Cash.Proof.node q56
       (RankCircuits.Cash.Proof.node q63 q144)))) => have q331 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q161 q325 q330 :); (RankCircuits.Cash.Proof.hfalse q331 :) :); have q333 := (Or.resolve_right
       (Or.imp q151 q159 (And.right (And.right q160))) q332 :); have q342 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q333 q260 q341 :);
       have q353 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q110 q127) q342 q352 :); have q359 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q284 q221 q358 :);
       have q369 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q353 q359 q368 :);
       have q374 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q67 q369 q373 :); (RankCircuits.Cash.Proof.hfalse q374 :)
     exact Classical.byContradiction q375)

set_option maxHeartbeats 4000000 in
lemma gy (y : A.Y) :
    Facet.GoodY (grouping A) (C.tint h) C.χ (C.b h y) (C.Y h y) := by
  have t := g.tiny
  refine ⟨spot_good (by (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1
                         have q5 := fun (q1 : ¬0 < C.δ) => have q2 : (C.δ : ℝ) ≤ 0 := ((not_lt.mp q1) :); have q3 : (0 : ℝ) < C.δ := ((And.left t) :); (lt_irrefl _ (by linear_combination q2 + q3 : (0 : ℝ) < 0) :)
                         exact Classical.byContradiction q5)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                   rename_i qi1
                                                                   let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                   let q3 := RankCircuits.Cash.Proof.pre h (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                                   have q4 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q5 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 h) q4
                                                                   let q6 := RankCircuits.Cash.Proof.pre C.q (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                                   have q7 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                                                   have q8 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.q) q5 q7
                                                                   have q9 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q8 (And.right (And.right (And.right (And.right t))))
                                                                   have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                   have q11 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                                                                   have q12 := @RankCircuits.Cash.Proof.normPowOne _ q2 _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 10)
                                                                   have q13 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                                                   have q14 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q13 rfl
                                                                   have q15 := @RankCircuits.Cash.Proof.powDouble _ q2 _ _ _ _ q12 q14
                                                                   have q16 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q13 rfl
                                                                   have q17 := @RankCircuits.Cash.Proof.powSucc _ q2 _ _ _ _ _ q15 (@RankCircuits.Cash.Proof.normNat ℝ q2 10) q16
                                                                   have q18 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q13 rfl
                                                                   have q19 := @RankCircuits.Cash.Proof.powDouble _ q2 _ _ _ _ q17 q18
                                                                   have q20 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q13 rfl
                                                                   have q21 := @RankCircuits.Cash.Proof.invConst _ q2 _ _ _ q19 q20
                                                                   have q22 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q13 rfl
                                                                   have q23 := @RankCircuits.Cash.Proof.normMul _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q21 q22
                                                                   have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q25 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.q) q24
                                                                   let q26 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q6
                                                                   have q27 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) q26
                                                                   have q28 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (Eq.trans q11 q23) q25 q27
                                                                   have q29 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q28 (And.left (And.right (And.right t)))
                                                                   have q30 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1000000, 0, 0⟩) rfl
                                                                   have q31 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
                                                                   have q32 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q6) rfl
                                                                   have q33 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q6)
                                                                   have q34 := @RankCircuits.Cash.Proof.mulL _ q2 _ _ _ _ _ _ q31 q32 q33
                                                                   have q35 := @RankCircuits.Cash.Proof.hmul _ q2 _ _ _ _ _ q29 q30 q34
                                                                   let q36 := RankCircuits.Cash.Proof.pre C.δ (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                                   have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q38 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.δ) q37
                                                                   have q39 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q36)
                                                                   have q40 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.q) q38 q39
                                                                   have q41 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q40 (And.left (And.right t))
                                                                   have q42 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨999999, 0, 0⟩) rfl
                                                                   have q43 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨999999, 0, 0⟩) (⟨999999, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q6) rfl
                                                                   have q44 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨999999, 0, 0⟩) (⟨0, 999999, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q36) rfl
                                                                   have q45 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨999999, 0, 0⟩ q6) (RankCircuits.Cash.Proof.leaf ⟨0, 999999, 0⟩ q36)
                                                                   have q46 := @RankCircuits.Cash.Proof.mulL _ q2 _ _ _ _ _ _ q43 q44 q45
                                                                   have q47 := @RankCircuits.Cash.Proof.hmul _ q2 _ _ _ _ _ q41 q42 q46
                                                                   have q48 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q6 (⟨0, 1000000, 0⟩) (⟨999999, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q49 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q26
                                                                   have q50 := @RankCircuits.Cash.Proof.left1 _ q2 _ _ _ _ _ q48 q49
                                                                   let q51 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q26
                                                                   have q52 := @RankCircuits.Cash.Proof.aj ℝ q2 q51 (RankCircuits.Cash.Proof.leaf ⟨0, 999999, 0⟩ q36)
                                                                   have q53 := @RankCircuits.Cash.Proof.right0 _ q2 _ _ _ _ _ q50 q52
                                                                   have q54 := @RankCircuits.Cash.Proof.hadd _ q2 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q35 q47 q53
                                                                   have q55 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                                                   have q56 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q55
                                                                   have q57 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q36)
                                                                   have q58 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.δ) q56 q57
                                                                   have q59 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ q58 (And.left t)
                                                                   have q60 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨999999, 0, 0⟩) (⟨999999, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q36) rfl
                                                                   have q61 := @RankCircuits.Cash.Proof.hmul _ q2 _ _ _ _ _ q59 q42 q60
                                                                   have q62 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q36 (⟨0, 999999, 0⟩) (⟨999999, 0, 0⟩) rfl
                                                                   have q63 := @RankCircuits.Cash.Proof.left1 ℝ q2 q51 (RankCircuits.Cash.Proof.leaf ⟨0, 999999, 0⟩ q36) (RankCircuits.Cash.Proof.leaf
                                                                     ⟨999999, 0, 0⟩ q36) RankCircuits.Cash.Proof.z q51 q62 (@RankCircuits.Cash.Proof.azr ℝ q2 q51)
                                                                   have q64 := @RankCircuits.Cash.Proof.hadd ℝ q2 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.node q51
                                                                     (RankCircuits.Cash.Proof.leaf ⟨0, 999999, 0⟩ q36)) (RankCircuits.Cash.Proof.leaf ⟨999999, 0, 0⟩ q36) q51 q54 q61 q63
                                                                   have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q66 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q65
                                                                   have q67 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                   have q68 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 h) q66 q67
                                                                   have q70 := @RankCircuits.Cash.Proof.left0 _ q2 _ _ _ _ _ q65 (@RankCircuits.Cash.Proof.azl ℝ q2 q26)
                                                                   have q71 := @RankCircuits.Cash.Proof.aj ℝ q2 q26 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                                                   have q72 := @RankCircuits.Cash.Proof.right0 _ q2 _ _ _ _ _ q70 q71
                                                                   have q74 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q75 := @RankCircuits.Cash.Proof.both _ q2 _ _ _ _ _ _ _ q24 q74 q55
                                                                   have q77 := fun (q1 : ¬h ≤ 1) => have q69 := (@RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ q68 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                                     have q73 := (@RankCircuits.Cash.Proof.hadd _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q64 q69 q72 :);
                                                                     have q76 := (@RankCircuits.Cash.Proof.hadd _ q2 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q9 q73 q75 :); (@RankCircuits.Cash.Proof.hfalse _ q2 q76 :)
                                                                   exact Classical.byContradiction q77)) (Sector.zero_mem_cone _),
    spot_offers (by (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     have q5 := fun (q1 : ¬0 < C.δ) => have q2 : (C.δ : ℝ) ≤ 0 := ((not_lt.mp q1) :); have q3 : (0 : ℝ) < C.δ := ((And.left t) :); (lt_irrefl _ (by linear_combination q2 + q3 : (0 : ℝ) < 0) :)
                     exact Classical.byContradiction q5)) g.pos g.le (by (set_option backward.isDefEq.respectTransparency false in
                                                                          rename_i qi1
                                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                          let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                          have q4 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                                                                          have q5 := @RankCircuits.Cash.Proof.normPowOne _ q3 _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 10)
                                                                          have q6 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                                                          have q7 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q6 rfl
                                                                          have q8 := @RankCircuits.Cash.Proof.powDouble _ q3 _ _ _ _ q5 q7
                                                                          have q9 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q6 rfl
                                                                          have q10 := @RankCircuits.Cash.Proof.powSucc _ q3 _ _ _ _ _ q8 (@RankCircuits.Cash.Proof.normNat ℝ q3 10) q9
                                                                          have q11 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q6 rfl
                                                                          have q12 := @RankCircuits.Cash.Proof.powDouble _ q3 _ _ _ _ q10 q11
                                                                          have q13 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q6 rfl
                                                                          have q14 := @RankCircuits.Cash.Proof.invConst _ q3 _ _ _ q12 q13
                                                                          have q15 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q6 rfl
                                                                          have q16 := @RankCircuits.Cash.Proof.normMul _ q3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q14 q15
                                                                          let q17 := RankCircuits.Cash.Proof.pre C.q (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                                          have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q19 := @RankCircuits.Cash.Proof.normNeg _ q3 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 C.q) q18
                                                                          have q20 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
                                                                          have q21 := @RankCircuits.Cash.Proof.normSub _ q3 _ _ _ _ _ (Eq.trans q4 q16) q19 q20
                                                                          have q22 := @RankCircuits.Cash.Proof.certify _ q3 RankCircuits.Cash.Proof.Kind.ge _ _ _ q21 (And.left (And.right (And.right t)))
                                                                          have q23 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl
                                                                          have q24 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨99999, 0, 999999⟩) rfl
                                                                          have q25 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨1, 0, 0⟩) (⟨99999, 0, 999999⟩) (⟨99999, 0, 999999⟩) q6 rfl
                                                                          have q26 := @RankCircuits.Cash.Proof.hmul _ q3 _ _ _ _ _ q23 q24 q25
                                                                          have q27 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) q6 rfl
                                                                          have q28 := @RankCircuits.Cash.Proof.invConst _ q3 _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 10) q27
                                                                          have q29 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) q6 rfl
                                                                          have q30 := @RankCircuits.Cash.Proof.normMul _ q3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q28 q29
                                                                          have q31 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 1 10) q30
                                                                          have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) rfl
                                                                          have q33 := @RankCircuits.Cash.Proof.normNeg _ q3 _ _ _ q31 q32
                                                                          have q34 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 9⟩ RankCircuits.Cash.Proof.eps)
                                                                          have q35 := @RankCircuits.Cash.Proof.normSub _ q3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 C.q) q33 q34
                                                                          have q37 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨99999, 0, 999999⟩) (⟨0, 1, 9⟩) (⟨0, 1, 999999⟩) rfl
                                                                          have q38 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17)
                                                                          have q39 := @RankCircuits.Cash.Proof.right0 _ q3 _ _ _ _ _ q37 q38
                                                                          have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) rfl
                                                                          have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have q43 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                                                          have q44 := @RankCircuits.Cash.Proof.both _ q3 _ _ _ _ _ _ _ q41 q42 q43
                                                                          have q46 := fun (q1 : ¬C.q ≤ 1 / 10) => have q36 := (@RankCircuits.Cash.Proof.certify _ q3 RankCircuits.Cash.Proof.Kind.gt _ _ _ q35
                                                                            (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q40 := (@RankCircuits.Cash.Proof.hadd _ q3 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q26 q36 q39 :);
                                                                            have q45 := (@RankCircuits.Cash.Proof.hadd _ q3 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q22 q40 q44 :); (@RankCircuits.Cash.Proof.hfalse _ q3 q45 :)
                                                                          exact Classical.byContradiction q46)) le_rfl,
    fun _ hp => ⟨_,rfl,cuff_cone (Sector.zero_mem_cone _) hp⟩,?_,?_⟩
  · intro p hp
    dsimp only [tint]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q11 := fun (q1 : ¬|p none - C.δ| ≤ C.q * C.δ) => have q2 : (0 : ℝ) < C.δ := ((And.left t) :); have q3 : (h : ℝ) ≤ C.q := ((And.right (And.right (And.right (And.right t)))) :); have q4 : (0 : ℝ) < C.δ := ((And.left t) :);
       have q5 : (C.δ : ℝ) ≤ C.q := ((And.left (And.right t)) :); have q6 : (0 : ℝ) < C.δ := ((And.left t) :); have q8 : ((|p none - C.δ|) : ℝ) ≤ (C.δ * h / 2) := ((cuff_vert hp) :);
       have q9 : ((C.q * C.δ) : ℝ) < (|p none - C.δ|) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (sub_pos.mpr q2)) (sub_nonneg.mpr q3)) + (mul_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr q4)
                                                                                                (sub_nonneg.mpr q5)) (sub_pos.mpr q6)) + 2 * q8 + 2 * q9 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q11)
  · intro p hp
    simp [χ,tint]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := C.δ⁻¹ * p none - 1
     let q3 := |q2|
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q6 := |p none - C.δ|
     let q7 := RankCircuits.Cash.Proof.pre (p none) 1 RankCircuits.Cash.Proof.eps
     have q8 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q9 := RankCircuits.Cash.Proof.pre C.δ 1 RankCircuits.Cash.Proof.eps
     have q10 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q11 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
     have q12 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q8 q10 q11
     have q13 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q12
     have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q16 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q14 q15 q11
     have q17 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) (RankCircuits.Cash.Proof.normNeg _ _ _ q13 q16) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q18 := @RankCircuits.Cash.Rules.abs_rule ℝ q5 (p none - C.δ)
     have q19 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q17 (And.left (And.right (And.right q18)))
     have q21 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 C.δ) q15
     let q22 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q9
     have q23 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q21 (@RankCircuits.Cash.Proof.azl ℝ q5 q22)
     have q25 := fun (q20 : C.δ = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q23 q20
     have q27 := RankCircuits.Cash.Proof.invOther _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 C.δ) (@RankCircuits.Cash.Proof.normAtom ℝ q5 C.δ) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (C.δ⁻¹))
     let q28 := RankCircuits.Cash.Proof.pre C.δ⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q29 := RankCircuits.Cash.Proof.preL C.δ _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q28)
     have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
     have q31 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 C.δ) q27 q30
     let q32 := RankCircuits.Cash.Proof.pre C.δ 1 q28
     have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q34 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q31 q33) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q36 := fun (q26 : C.δ * C.δ⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q34 q26
     have q37 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q5 C.δ)
     have q38 := Or.imp q25 q36 (And.right (And.right (And.right q37)))
     have q40 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q11
     let q41 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9
     have q42 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 C.δ) q40 (@RankCircuits.Cash.Proof.azr ℝ q5 q41)
     have q43 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q42 (And.left t)
     have q45 := fun (q39 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q22) => have q44 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q39 q43 q10 :); (RankCircuits.Cash.Proof.hfalse q44 :)
     have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q9) rfl
     have q47 := RankCircuits.Cash.Proof.preB C.δ _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q28)
     have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q47 rfl
     let q49 := RankCircuits.Cash.Proof.pre C.δ 2 q28
     let q50 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q49
     have q51 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q46 q48 (@RankCircuits.Cash.Proof.ajs ℝ q5 q41 q50)
     have q52 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q38 q45) q51
     have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q49) (@Eq.refl Bool true)
     have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q9) rfl
     let q55 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q49
     have q56 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q53 q54 (@RankCircuits.Cash.Proof.aj ℝ q5 q55 q22)
     have q57 := RankCircuits.Cash.Proof.preL (C.δ⁻¹) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q7)
     have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
     have q59 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (C.δ⁻¹)) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (p none)) q58
     have q60 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q61 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q60
     have q62 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q59 q61 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q63 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q64 := RankCircuits.Cash.Proof.pre C.δ⁻¹ 1 q7
     have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q66 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q63 q65 q11
     have q67 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q68 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q64
     let q69 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q64
     have q70 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q68 (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q69 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q60 q67 q11
     have q71 := RankCircuits.Cash.Proof.normNeg _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q62 q66) q70
     have q72 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q71 (@RankCircuits.Cash.Proof.right0 ℝ _ _ q69 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q69))
     have q73 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q5 q2)
     have q74 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q72 (And.left (And.right q73))
     have q75 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ q22 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q21 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q22)) (And.left
       (And.right t))
     have q76 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q9)
     have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q76 rfl
     let q78 := RankCircuits.Cash.Proof.pre C.q 1 RankCircuits.Cash.Proof.eps
     have q79 := RankCircuits.Cash.Proof.preL q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q78)
     have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 rfl
     let q81 := RankCircuits.Cash.Proof.pre q3 1 q9
     let q82 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q81
     let q83 := RankCircuits.Cash.Proof.pre q3 1 q78
     let q84 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q83
     have q85 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q77 q80 (@RankCircuits.Cash.Proof.ajs ℝ q5 q82 q84)
     have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q9) rfl
     have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q78) rfl
     let q88 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q78
     have q89 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q86 q87 (@RankCircuits.Cash.Proof.aj ℝ q5 q41 q88)
     let q90 := RankCircuits.Cash.Proof.node q41 q88
     let q91 := RankCircuits.Cash.Proof.node q84 q82
     have q92 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q89 q85 (@RankCircuits.Cash.Proof.ajs ℝ q5 q90 q91)
     have q93 := @RankCircuits.Cash.Proof.preR ℝ _ C.δ q64 RankCircuits.Cash.Proof.eps q64 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q64)
     have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q93 (@Eq.refl Bool true)
     have q95 := RankCircuits.Cash.Proof.preR C.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q64)
     have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q95 (@Eq.refl Bool true)
     let q97 := RankCircuits.Cash.Proof.pre C.δ 1 q64
     let q98 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q97
     let q99 := RankCircuits.Cash.Proof.pre C.q 1 q64
     let q100 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q99
     have q101 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q94 q96 (@RankCircuits.Cash.Proof.aj ℝ q5 q98 q100)
     have q102 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q92 q101 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q103 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q74 q75 q102
     let q104 := RankCircuits.Cash.Proof.node q98 q100
     have q105 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q10 (@RankCircuits.Cash.Proof.azl ℝ q5 q88)
     let q106 := RankCircuits.Cash.Proof.node q91 q88
     have q107 := @RankCircuits.Cash.Proof.right1 ℝ _ q91 q90 q22 q88 q106 q105 (@RankCircuits.Cash.Proof.aj ℝ q5 q91 q88)
     have q108 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q55 q104) q106
     have q109 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q55 q104) q107 q108
     have q110 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q52 q56) q103 q109
     have q111 := @RankCircuits.Cash.Rules.div_rule ℝ q5 (C.δ * h) 2
     have q112 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
     have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q112 rfl
     have q114 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) q113
     let q115 := RankCircuits.Cash.Proof.pre h 1 q9
     have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q115) rfl
     have q117 := RankCircuits.Cash.Proof.preR h _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q9)
     have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q117 rfl
     have q119 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 C.δ) (@RankCircuits.Cash.Proof.normAtom ℝ q5 h) q118
     have q120 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q119 q114 q116
     let q121 := RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps
     have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q121 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q123 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) q122
     let q124 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q115
     let q125 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q121
     have q126 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q111 q120) q123 (@RankCircuits.Cash.Proof.ajs ℝ q5 q124 q125)
     have q127 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q126 (cuff_vert hp)
     let q128 := RankCircuits.Cash.Proof.node q104 q125
     have q129 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q104 q125) (@RankCircuits.Cash.Proof.aj ℝ q5 q55 q128)
     let q130 := RankCircuits.Cash.Proof.node q55 q128
     have q131 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q129 (@RankCircuits.Cash.Proof.aj ℝ q5 q130 q124)
     have q132 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q130 q124) q106
     have q133 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q131 q132
     have q134 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q110 q127 q133
     have q135 := @RankCircuits.Cash.Proof.preR ℝ _ q6 q32 RankCircuits.Cash.Proof.eps q32 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q32)
     have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q135 (@Eq.refl Bool true)
     have q137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL C.δ _ _ _ 1 q57) (@Eq.refl Bool true)
     let q138 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q97
     have q139 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q137 q48 (@RankCircuits.Cash.Proof.ajs ℝ q5 q138 q50)
     let q140 := RankCircuits.Cash.Proof.pre q6 1 q32
     let q141 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q140
     have q142 := @RankCircuits.Cash.Proof.ajs ℝ q5 q141 (RankCircuits.Cash.Proof.node q50 q138)
     have q143 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q136 q139 q142
     have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q121) (@Eq.refl Bool true)
     have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q7) rfl
     let q146 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7
     have q147 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q145 q46 (@RankCircuits.Cash.Proof.aj ℝ q5 q146 q41)
     let q148 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q121
     let q149 := RankCircuits.Cash.Proof.node q146 q41
     have q150 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q144 q147 (@RankCircuits.Cash.Proof.aj ℝ q5 q148 q149)
     let q151 := RankCircuits.Cash.Proof.node q138 q148
     have q152 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q148 q138) (@RankCircuits.Cash.Proof.aj ℝ q5 q50 q151)
     have q153 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q50 q151) (RankCircuits.Cash.Proof.node q141 q149)
     have q154 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q152 (@RankCircuits.Cash.Proof.ajs ℝ q5 q149 q141) q153
     have q155 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q150 q143 q154
     have q156 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q38 q45) q155
     let q158 := |q2|
     let q159 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
     have q160 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q159 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q161 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q160
     let q162 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q159
     have q163 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q162
     let q164 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q162
     have q165 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q163 (@RankCircuits.Cash.Proof.aj ℝ q5 q164 q69)
     have q166 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q62 q161 q165
     have q168 := fun (q157 : q158 = q2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q166 q157
     have q171 := fun (q169 : q158 = -q2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q3 _ q162 _ (RankCircuits.Cash.Proof.normNeg _ _ _ q62 q66) q161
       (@RankCircuits.Cash.Proof.left0 ℝ _ _ q68 q162 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q162) (@RankCircuits.Cash.Proof.aj ℝ _ _ q68))) q169
     have q173 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q3 q2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q62 q66)
       (@RankCircuits.Cash.Proof.right0 ℝ _ _ q68 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q68))) (And.left q73)
     have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q9) rfl
     have q175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q78) rfl
     let q176 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q78
     have q177 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q174 q175 (@RankCircuits.Cash.Proof.aj ℝ q5 q22 q176)
     let q178 := RankCircuits.Cash.Proof.node q22 q176
     have q179 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q177 q85 (@RankCircuits.Cash.Proof.ajs ℝ q5 q178 q91)
     have q180 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q93 rfl
     have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q95 rfl
     let q182 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q99
     have q183 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q180 q181 (@RankCircuits.Cash.Proof.aj ℝ q5 q138 q182)
     have q184 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.node q91 q178) (RankCircuits.Cash.Proof.node q138 q182)
     have q185 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q179 q183 q184
     have q186 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q173 q75 q185
     have q187 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1000000, 0, 0⟩) rfl
     have q188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q83) (@Eq.refl Bool true)
     have q189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q81) (@Eq.refl Bool true)
     let q190 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q83
     let q191 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q81
     have q192 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q188 q189 (@RankCircuits.Cash.Proof.aj ℝ q5 q190 q191)
     have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q9) rfl
     have q194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q78) rfl
     let q195 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q9
     let q196 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q78
     have q197 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q193 q194 (@RankCircuits.Cash.Proof.aj ℝ q5 q195 q196)
     let q198 := RankCircuits.Cash.Proof.node q190 q191
     let q199 := RankCircuits.Cash.Proof.node q195 q196
     have q200 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q192 q197 (@RankCircuits.Cash.Proof.aj ℝ q5 q198 q199)
     have q201 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q97) (@Eq.refl Bool true)
     have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q99) (@Eq.refl Bool true)
     let q203 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q97
     let q204 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q99
     have q205 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q201 q202 (@RankCircuits.Cash.Proof.aj ℝ q5 q203 q204)
     let q206 := RankCircuits.Cash.Proof.node q203 q204
     have q207 := @RankCircuits.Cash.Proof.aj ℝ q5 q206 (RankCircuits.Cash.Proof.node q198 q199)
     have q208 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q205 q200 q207
     have q209 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q186 q187 q208
     let q210 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q49
     have q211 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q9 (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
     have q212 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q211 (@RankCircuits.Cash.Proof.azl ℝ q5 q196)
     let q213 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q9
     let q214 := RankCircuits.Cash.Proof.node q198 q196
     have q215 := @RankCircuits.Cash.Proof.right1 ℝ _ q198 q199 q213 q196 q214 q212 (@RankCircuits.Cash.Proof.aj ℝ q5 q198 q196)
     let q216 := RankCircuits.Cash.Proof.node q210 q206
     have q217 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q210 q206) q215 (@RankCircuits.Cash.Proof.aj ℝ q5 q216 q214)
     have q218 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q49) rfl
     have q219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q9) rfl
     have q220 := @RankCircuits.Cash.Proof.mulL ℝ _ q50 q41 (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ RankCircuits.Cash.Proof.eps) q210 q213 (RankCircuits.Cash.Proof.node q210 q213) q218 q219 (@RankCircuits.Cash.Proof.aj ℝ q5 q210 q213)
     have q221 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q52 q220) q209 q217
     have q222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q49) rfl
     have q223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q97) rfl
     have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q121) (@Eq.refl Bool true)
     let q225 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q97
     let q226 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q121
     have q227 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q223 q224 (@RankCircuits.Cash.Proof.aj ℝ q5 q225 q226)
     let q228 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q49
     have q229 := @RankCircuits.Cash.Proof.aj ℝ q5 q228 (RankCircuits.Cash.Proof.node q225 q226)
     have q230 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q222 q227 q229
     have q231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q140) (@Eq.refl Bool true)
     have q232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q7) rfl
     have q233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q9) rfl
     have q234 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q232 q233 (@RankCircuits.Cash.Proof.aj ℝ _ _ q195)
     let q235 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q140
     let q236 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q7
     have q237 := @RankCircuits.Cash.Proof.aj ℝ q5 q235 (RankCircuits.Cash.Proof.node q236 q195)
     have q238 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q231 q234 q237
     have q239 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q230 q238 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q240 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q241 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
     have q242 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 10)
     have q243 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q112 rfl
     have q244 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q242 q243
     have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q112 rfl
     have q246 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q244 (@RankCircuits.Cash.Proof.normNat ℝ q5 10) q245
     have q247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q112 rfl
     have q248 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q246 q247
     have q249 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q112 rfl
     have q250 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q112 rfl
     have q251 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (RankCircuits.Cash.Proof.invConst _ _ _ q248 q249) q250
     have q252 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q253 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 C.q) q252
     have q254 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) q88
     have q255 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q241 q251) q253 q254
     have q256 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q255 (And.left (And.right (And.right t)))
     have q257 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q112 rfl
     have q258 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q78) rfl
     let q259 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q78
     have q260 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q259
     have q261 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q257 q258 q260
     have q262 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q256 q187 q261
     have q263 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q112 rfl
     have q264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q159) (@Eq.refl Bool true)
     let q265 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q159
     have q266 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q265
     have q267 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q263 q264 q266
     have q268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q78) rfl
     have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) q79 rfl
     let q270 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q83
     have q271 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q268 q269 (@RankCircuits.Cash.Proof.ajs ℝ q5 q259 q270)
     let q272 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q265
     have q273 := @RankCircuits.Cash.Proof.aj ℝ q5 q272 (RankCircuits.Cash.Proof.node q270 q259)
     have q274 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q267 q271 q273
     have q275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q64) rfl
     have q276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) q95 rfl
     let q277 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q99
     have q278 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q275 q276 (@RankCircuits.Cash.Proof.ajs ℝ q5 q68 q277)
     have q279 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q277
     let q280 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q277
     have q281 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q279 (@RankCircuits.Cash.Proof.aj ℝ q5 q280 q265)
     let q282 := RankCircuits.Cash.Proof.node q68 q270
     have q283 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q270 q68) (@RankCircuits.Cash.Proof.aj ℝ q5 q282 q259)
     have q284 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q280 q265) (RankCircuits.Cash.Proof.node q282 q259)
     have q285 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q281 q283 q284
     have q286 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q274 q278 q285
     have q287 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q173 q262 q286
     have q288 := @RankCircuits.Cash.Proof.ajs ℝ q5 q228 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     let q289 := RankCircuits.Cash.Proof.node q225 q277
     have q290 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q225 q277) (@RankCircuits.Cash.Proof.aj ℝ q5 q289 q226)
     let q291 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q228
     let q292 := RankCircuits.Cash.Proof.node q289 q226
     have q293 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q288 q290 (@RankCircuits.Cash.Proof.aj ℝ q5 q291 q292)
     let q294 := RankCircuits.Cash.Proof.node q291 q292
     have q295 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q293 (@RankCircuits.Cash.Proof.aj ℝ q5 q294 q265)
     let q296 := RankCircuits.Cash.Proof.node q68 q235
     have q297 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q235 q68) (@RankCircuits.Cash.Proof.aj ℝ q5 q296 q270)
     let q298 := RankCircuits.Cash.Proof.node q195 q259
     have q299 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q195 q259) (@RankCircuits.Cash.Proof.aj ℝ q5 q236 q298)
     let q300 := RankCircuits.Cash.Proof.node q296 q270
     let q301 := RankCircuits.Cash.Proof.node q236 q298
     have q302 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q297 q299 (@RankCircuits.Cash.Proof.aj ℝ q5 q300 q301)
     have q303 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q294 q265) (RankCircuits.Cash.Proof.node q300 q301)
     have q304 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q295 q302 q303
     have q305 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q156 q239) q287 q304
     have q306 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q6 _ q148 q149 _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) q13 (@RankCircuits.Cash.Proof.aj ℝ q5 q148 q149))
       (And.left (And.right q18))
     have q307 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q121) rfl
     have q308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q7) rfl
     have q309 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q308 q219 (@RankCircuits.Cash.Proof.aj ℝ _ _ q213)
     let q310 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q121
     have q311 := @RankCircuits.Cash.Proof.aj ℝ q5 q310 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q7) q213)
     have q312 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q307 q309 q311
     have q313 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q306 q187 q312
     have q314 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q121 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
     have q315 := @RankCircuits.Cash.Proof.left1 ℝ _ q289 q226 q310 RankCircuits.Cash.Proof.z q289 q314 (@RankCircuits.Cash.Proof.azr ℝ q5 q289)
     let q316 := RankCircuits.Cash.Proof.node q291 q289
     have q317 := @RankCircuits.Cash.Proof.left1 ℝ _ q291 q292 q310 q289 q316 q315 (@RankCircuits.Cash.Proof.aj ℝ q5 q291 q289)
     have q318 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q317 (@RankCircuits.Cash.Proof.aj ℝ q5 q316 q265)
     have q319 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q7 (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
     have q320 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
     have q321 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q320 (@RankCircuits.Cash.Proof.azl ℝ q5 q259)
     have q322 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q319 q321 (@RankCircuits.Cash.Proof.azl ℝ q5 q259)
     have q323 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q322 (@RankCircuits.Cash.Proof.aj ℝ q5 q300 q259)
     have q324 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q318 q323 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q325 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q305 q313 q324
     have q326 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q49 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
     have q327 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q328 := @RankCircuits.Cash.Proof.right1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q228 q210 RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q326 q327
     have q329 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q97 (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
     have q330 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q99 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
     have q331 := @RankCircuits.Cash.Proof.both ℝ _ q203 q204 q225 q277 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q329 q330 q11
     have q332 := @RankCircuits.Cash.Proof.both ℝ _ q210 q206 q291 q289 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q328 q331 q327
     have q333 := @RankCircuits.Cash.Proof.right0 ℝ _ q316 q265 q216 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q272 q332 q266
     have q334 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q78 (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
     have q335 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q83 (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
     have q336 := @RankCircuits.Cash.Proof.left0 ℝ _ q190 q191 q270 RankCircuits.Cash.Proof.z q191 q335 (@RankCircuits.Cash.Proof.azl ℝ q5 q191)
     let q337 := RankCircuits.Cash.Proof.node q296 q191
     have q338 := @RankCircuits.Cash.Proof.right1 ℝ _ q296 q270 q198 q191 q337 q336 (@RankCircuits.Cash.Proof.aj ℝ q5 q296 q191)
     have q339 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q338 q334 (@RankCircuits.Cash.Proof.azr ℝ q5 q337)
     have q340 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q333 q339 (@RankCircuits.Cash.Proof.aj ℝ q5 q272 q337)
     have q341 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q221 q325 q340
     have q342 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q38 q45) (@RankCircuits.Cash.Proof.mulL ℝ _ _ _ q148 q148 q141 _ q144 q136 (@RankCircuits.Cash.Proof.aj ℝ _ q148 q141))
     have q343 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q140) rfl
     let q344 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q140
     have q345 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q307 q343 (@RankCircuits.Cash.Proof.aj ℝ q5 q310 q344)
     have q346 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre h 1 RankCircuits.Cash.Proof.eps)
     have q347 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q346 rfl
     have q348 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 h) q114 q347
     have q349 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 h 2) q348
     have q350 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre h 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q351 := @RankCircuits.Cash.Proof.aj ℝ q5 q265 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ (RankCircuits.Cash.Proof.pre h 1 RankCircuits.Cash.Proof.eps))
     have q352 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q349 q350) q351
     have q354 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
     have q355 := RankCircuits.Cash.Proof.preL h _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q9)
     have q356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q355 rfl
     let q357 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81
     let q358 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q115
     have q359 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q354 q356 (@RankCircuits.Cash.Proof.ajs ℝ q5 q357 q358)
     have q361 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1000000, 0, 0⟩) (⟨0, 500000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q115) rfl
     have q362 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q81) rfl
     let q363 := RankCircuits.Cash.Proof.leaf ⟨0, 500000, 0⟩ q115
     let q364 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q81
     have q365 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q361 q362 (@RankCircuits.Cash.Proof.aj ℝ q5 q363 q364)
     have q367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q121) rfl
     have q368 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1000000, 0, 0⟩) (⟨500000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q115) rfl
     let q369 := RankCircuits.Cash.Proof.leaf ⟨500000, 0, 0⟩ q115
     have q370 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q367 q368 (@RankCircuits.Cash.Proof.aj ℝ q5 q226 q369)
     have q371 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q127 q187 q370
     have q372 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q115 (⟨500000, 0, 0⟩) (⟨0, 500000, 0⟩) rfl
     have q373 := @RankCircuits.Cash.Proof.left1 ℝ _ q226 q369 q363 RankCircuits.Cash.Proof.z q226 q372 (@RankCircuits.Cash.Proof.azr ℝ q5 q226)
     have q374 := @RankCircuits.Cash.Proof.right0 ℝ _ q363 q364 (RankCircuits.Cash.Proof.node q226 q369) q226 (RankCircuits.Cash.Proof.node q226 q364) q373 (@RankCircuits.Cash.Proof.aj ℝ q5 q226 q364)
     have q377 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q140 (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
     have q378 := @RankCircuits.Cash.Proof.left1 ℝ _ q68 q235 q344 RankCircuits.Cash.Proof.z q68 q377 (@RankCircuits.Cash.Proof.azr ℝ q5 q68)
     have q379 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q81 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
     have q380 := @RankCircuits.Cash.Proof.both ℝ _ q296 q191 q344 q364 q68 RankCircuits.Cash.Proof.z q68 q378 q379 (@RankCircuits.Cash.Proof.azr ℝ q5 q68)
     have q381 := @RankCircuits.Cash.Proof.left1 ℝ _ q272 q337 (RankCircuits.Cash.Proof.node q344 q364) q68 (RankCircuits.Cash.Proof.node q272 q68) q380 (@RankCircuits.Cash.Proof.aj ℝ q5 q272 q68)
     have q383 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q159 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q384 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q63 q383 q11
     have q385 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q384 q65 q11
     have q389 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q64) rfl
     have q390 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q159) rfl
     let q391 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ q159
     have q392 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) q391
     have q393 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q250 q390 q392
     let q394 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ q64
     have q395 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) q391) q394
     have q396 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q393 q389 q395
     have q397 := @RankCircuits.Cash.Proof.ajs ℝ q5 q50 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps)
     let q398 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) q50
     have q399 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q397 (@RankCircuits.Cash.Proof.aj ℝ q5 q398 q151)
     let q400 := RankCircuits.Cash.Proof.node q398 q151
     have q401 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q399 (@RankCircuits.Cash.Proof.aj ℝ q5 q400 q391)
     let q402 := RankCircuits.Cash.Proof.node q394 q141
     have q403 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q141 q394) (@RankCircuits.Cash.Proof.aj ℝ q5 q402 q149)
     have q404 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q400 q391) (RankCircuits.Cash.Proof.node q402 q149)
     have q405 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q401 q403 q404
     have q407 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q408 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps)
     have q409 := @RankCircuits.Cash.Proof.right1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) q50 q55 RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) q407 q408
     have q410 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q97 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q411 := @RankCircuits.Cash.Proof.left0 ℝ _ q98 q100 q138 RankCircuits.Cash.Proof.z q100 q410 (@RankCircuits.Cash.Proof.azl ℝ q5 q100)
     have q412 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q121 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q413 := @RankCircuits.Cash.Proof.both ℝ _ q104 q125 q138 q148 q100 RankCircuits.Cash.Proof.z q100 q411 q412 (@RankCircuits.Cash.Proof.azr ℝ q5 q100)
     have q414 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) q100
     let q415 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) q100
     have q416 := @RankCircuits.Cash.Proof.both ℝ _ q55 q128 q398 q151 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) q100 q415 q409 q413 q414
     let q417 := RankCircuits.Cash.Proof.node q391 q124
     have q418 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q416 (@RankCircuits.Cash.Proof.ajs ℝ q5 q124 q391) (@RankCircuits.Cash.Proof.aj ℝ q5 q415 q417)
     let q419 := RankCircuits.Cash.Proof.node q146 q90
     have q420 := @RankCircuits.Cash.Proof.right1 ℝ _ q146 q41 q88 q90 q419 (@RankCircuits.Cash.Proof.ajs ℝ q5 q88 q41) (@RankCircuits.Cash.Proof.aj ℝ q5 q146 q90)
     let q421 := RankCircuits.Cash.Proof.node q402 q91
     have q422 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q91 q402) q420 (@RankCircuits.Cash.Proof.aj ℝ q5 q421 q419)
     have q423 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q415 q417) (RankCircuits.Cash.Proof.node q421 q419)
     have q424 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q418 q422 q423
     have q426 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q112 rfl
     have q427 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q265
     have q428 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q426 q264 q427
     have q429 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q78) rfl
     have q430 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q429 q269 (@RankCircuits.Cash.Proof.ajs ℝ q5 q196 q270)
     have q431 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q265) (RankCircuits.Cash.Proof.node q270 q196)
     have q432 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q428 q430 q431
     have q433 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q64) rfl
     have q434 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) q95 rfl
     have q435 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q259 q69 q69 q204 (RankCircuits.Cash.Proof.node q204 q69) q433 q434 (@RankCircuits.Cash.Proof.ajs ℝ q5 q69 q204)
     have q436 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q204
     let q437 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q204
     have q438 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q436 (@RankCircuits.Cash.Proof.aj ℝ q5 q437 q265)
     let q439 := RankCircuits.Cash.Proof.node q69 q270
     have q440 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q270 q69) (@RankCircuits.Cash.Proof.aj ℝ q5 q439 q196)
     have q441 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q437 q265) (RankCircuits.Cash.Proof.node q439 q196)
     have q442 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q438 q440 q441
     have q443 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q432 q435 q442
     have q444 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q74 q262 q443
     have q445 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999⟩) rfl
     have q446 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q159) rfl
     have q447 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q112 rfl
     have q448 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q99) rfl
     have q449 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q182
     let q450 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q182
     have q451 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q204 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q182 q450 q447 q448 q449
     let q452 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ q159
     have q453 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q451 q446 (@RankCircuits.Cash.Proof.aj ℝ q5 q450 q452)
     have q454 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q78) rfl
     have q455 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q64) rfl
     have q456 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q83) rfl
     let q457 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ q64
     let q458 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q83
     have q459 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q455 q456 (@RankCircuits.Cash.Proof.aj ℝ q5 q457 q458)
     let q460 := RankCircuits.Cash.Proof.node q457 q458
     have q461 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q459 q454 (@RankCircuits.Cash.Proof.aj ℝ q5 q460 q176)
     have q462 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q450 q452) (RankCircuits.Cash.Proof.node q460 q176)
     have q463 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q453 q461 q462
     have q464 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q444 q445 q463
     let q465 := RankCircuits.Cash.Proof.node q182 q125
     have q466 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q465
     have q467 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q182 q125) q466
     let q468 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q465
     have q469 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q467 (@RankCircuits.Cash.Proof.aj ℝ q5 q468 q452)
     let q470 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q140
     let q471 := RankCircuits.Cash.Proof.node q457 q470
     have q472 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q457 q470) (@RankCircuits.Cash.Proof.aj ℝ q5 q471 q458)
     let q473 := RankCircuits.Cash.Proof.node q471 q458
     have q474 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q472 (@RankCircuits.Cash.Proof.aj ℝ q5 q473 q176)
     have q475 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q468 q452) (RankCircuits.Cash.Proof.node q473 q176)
     have q476 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q469 q474 q475
     have q477 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q121) rfl
     have q478 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q140) rfl
     have q479 := @RankCircuits.Cash.Proof.mulL ℝ _ q148 q141 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q125 q470 (RankCircuits.Cash.Proof.node q125 q470) q477 q478 (@RankCircuits.Cash.Proof.aj ℝ q5 q125 q470)
     have q480 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q464 (RankCircuits.Cash.Proof.heqMul _ _ _ q342 q479) q476
     let q481 := RankCircuits.Cash.Proof.node q452 q358
     have q482 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q452 q358) (@RankCircuits.Cash.Proof.aj ℝ q5 q468 q481)
     let q483 := RankCircuits.Cash.Proof.node q458 q357
     have q484 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q458 q357) (@RankCircuits.Cash.Proof.aj ℝ q5 q471 q483)
     let q485 := RankCircuits.Cash.Proof.node q471 q483
     have q486 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q484 (@RankCircuits.Cash.Proof.aj ℝ q5 q485 q176)
     have q487 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q468 q481) (RankCircuits.Cash.Proof.node q485 q176)
     have q488 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q482 q486 q487
     have q490 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) rfl
     have q491 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q492 := @RankCircuits.Cash.Proof.right0 ℝ _ q182 q125 q100 RankCircuits.Cash.Proof.z q125 q491 (@RankCircuits.Cash.Proof.azl ℝ q5 q125)
     have q493 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) q100 (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q465 RankCircuits.Cash.Proof.z q125 q125 q490 q492 (@RankCircuits.Cash.Proof.azl ℝ q5 q125)
     have q494 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q159 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
     have q495 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q115 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q496 := @RankCircuits.Cash.Proof.both ℝ _ q391 q124 q452 q358 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q494 q495 q11
     have q497 := @RankCircuits.Cash.Proof.both ℝ _ q415 q417 q468 q481 q125 RankCircuits.Cash.Proof.z q125 q493 q496 (@RankCircuits.Cash.Proof.azr ℝ q5 q125)
     have q498 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q64 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
     have q499 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q140 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q500 := @RankCircuits.Cash.Proof.both ℝ _ q394 q141 q457 q470 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q498 q499 q11
     have q501 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q502 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q503 := @RankCircuits.Cash.Proof.both ℝ _ q84 q82 q458 q357 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q501 q502 q11
     have q504 := @RankCircuits.Cash.Proof.both ℝ _ q402 q91 q471 q483 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q500 q503 q11
     have q505 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q506 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q505 (@RankCircuits.Cash.Proof.azr ℝ q5 q41)
     have q507 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q506 (@RankCircuits.Cash.Proof.aj ℝ q5 q146 q41)
     have q508 := @RankCircuits.Cash.Proof.both ℝ _ q421 q419 q485 q176 RankCircuits.Cash.Proof.z q149 q149 q504 q507 (@RankCircuits.Cash.Proof.azl ℝ q5 q149)
     have q509 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q497 q508 (@RankCircuits.Cash.Proof.aj ℝ q5 q125 q149)
     have q512 := fun (q1 : ¬q3 ≤ h / 2) => have q353 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q352 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
       have q360 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q353 q43 q359 :); have q366 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q360 q187 q365 :);
       have q375 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q371 q366 q374 :); have q376 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _
       (RankCircuits.Cash.Proof.heqMul _ _ _ q342 q345) q375 (@RankCircuits.Cash.Proof.both ℝ _ q310 q344 q226 q364 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q121 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.aj ℝ _ q344 q364)
       (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); have q382 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q341 q376 q381 :); have q387 := (fun
       (q172 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q164 q69)) => have q386 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q172 q382 q385 :);
       (RankCircuits.Cash.Proof.hfalse q386 :) :); have q388 := (Or.resolve_left (Or.imp q168 q171 (And.right (And.right q73))) q387 :); have q406 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q156
       (RankCircuits.Cash.Proof.heqMul _ _ _ q388 q396) q405 :); have q425 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q134 q406 q424 :);
       have q489 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q480 q360 q488 :);
       have q510 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q425 q489 q509 :); have q511 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q19 q510
       (@RankCircuits.Cash.Proof.both ℝ _ q148 _ q125 q149 _ _ _ q122 q12 q11) :); (RankCircuits.Cash.Proof.hfalse q511 :)
     exact Classical.byContradiction q512)

lemma gz (i : C.I) :
    Facet.GoodZ (grouping A) (C.tint h) (C.Z h i) := by
  have t := g.tiny
  have v := C.shift_in i g.pos
  refine ⟨spot_good zero_lt_one (by (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1
                                     let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                     let q3 := RankCircuits.Cash.Proof.pre h (nat_lit 1) RankCircuits.Cash.Proof.eps
                                     have q4 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q5 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 h) q4
                                     let q6 := RankCircuits.Cash.Proof.pre C.q (nat_lit 1) RankCircuits.Cash.Proof.eps
                                     have q7 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                     have q8 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.q) q5 q7
                                     have q9 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q8 (And.right (And.right (And.right (And.right t))))
                                     have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                     have q11 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                                     have q12 := @RankCircuits.Cash.Proof.normPowOne _ q2 _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 10)
                                     have q13 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                     have q14 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q13 rfl
                                     have q15 := @RankCircuits.Cash.Proof.powDouble _ q2 _ _ _ _ q12 q14
                                     have q16 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q13 rfl
                                     have q17 := @RankCircuits.Cash.Proof.powSucc _ q2 _ _ _ _ _ q15 (@RankCircuits.Cash.Proof.normNat ℝ q2 10) q16
                                     have q18 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q13 rfl
                                     have q19 := @RankCircuits.Cash.Proof.powDouble _ q2 _ _ _ _ q17 q18
                                     have q20 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q13 rfl
                                     have q21 := @RankCircuits.Cash.Proof.invConst _ q2 _ _ _ q19 q20
                                     have q22 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q13 rfl
                                     have q23 := @RankCircuits.Cash.Proof.normMul _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q21 q22
                                     have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q25 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.q) q24
                                     let q26 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q6
                                     have q27 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) q26
                                     have q28 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (Eq.trans q11 q23) q25 q27
                                     have q29 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q28 (And.left (And.right (And.right t)))
                                     have q30 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1000000, 0, 0⟩) rfl
                                     have q31 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
                                     have q32 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q6) rfl
                                     have q33 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q6)
                                     have q34 := @RankCircuits.Cash.Proof.mulL _ q2 _ _ _ _ _ _ q31 q32 q33
                                     have q35 := @RankCircuits.Cash.Proof.hmul _ q2 _ _ _ _ _ q29 q30 q34
                                     let q36 := RankCircuits.Cash.Proof.pre C.δ (nat_lit 1) RankCircuits.Cash.Proof.eps
                                     have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q38 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.δ) q37
                                     have q39 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q36)
                                     have q40 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.q) q38 q39
                                     have q41 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q40 (And.left (And.right t))
                                     have q42 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨999999, 0, 0⟩) rfl
                                     have q43 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨999999, 0, 0⟩) (⟨999999, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q6) rfl
                                     have q44 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨999999, 0, 0⟩) (⟨0, 999999, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q36) rfl
                                     have q45 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨999999, 0, 0⟩ q6) (RankCircuits.Cash.Proof.leaf ⟨0, 999999, 0⟩ q36)
                                     have q46 := @RankCircuits.Cash.Proof.mulL _ q2 _ _ _ _ _ _ q43 q44 q45
                                     have q47 := @RankCircuits.Cash.Proof.hmul _ q2 _ _ _ _ _ q41 q42 q46
                                     have q48 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q6 (⟨0, 1000000, 0⟩) (⟨999999, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q49 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q26
                                     have q50 := @RankCircuits.Cash.Proof.left1 _ q2 _ _ _ _ _ q48 q49
                                     let q51 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q26
                                     have q52 := @RankCircuits.Cash.Proof.aj ℝ q2 q51 (RankCircuits.Cash.Proof.leaf ⟨0, 999999, 0⟩ q36)
                                     have q53 := @RankCircuits.Cash.Proof.right0 _ q2 _ _ _ _ _ q50 q52
                                     have q54 := @RankCircuits.Cash.Proof.hadd _ q2 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q35 q47 q53
                                     have q55 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                     have q56 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q55
                                     have q57 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q36)
                                     have q58 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.δ) q56 q57
                                     have q59 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ q58 (And.left t)
                                     have q60 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨999999, 0, 0⟩) (⟨999999, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q36) rfl
                                     have q61 := @RankCircuits.Cash.Proof.hmul _ q2 _ _ _ _ _ q59 q42 q60
                                     have q62 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q36 (⟨0, 999999, 0⟩) (⟨999999, 0, 0⟩) rfl
                                     have q63 := @RankCircuits.Cash.Proof.left1 ℝ q2 q51 (RankCircuits.Cash.Proof.leaf ⟨0, 999999, 0⟩ q36) (RankCircuits.Cash.Proof.leaf ⟨999999, 0, 0⟩ q36) RankCircuits.Cash.Proof.z q51 q62
                                       (@RankCircuits.Cash.Proof.azr ℝ q2 q51)
                                     have q64 := @RankCircuits.Cash.Proof.hadd ℝ q2 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.node q51 (RankCircuits.Cash.Proof.leaf ⟨0, 999999, 0⟩ q36))
                                       (RankCircuits.Cash.Proof.leaf ⟨999999, 0, 0⟩ q36) q51 q54 q61 q63
                                     have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q66 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q65
                                     have q67 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                     have q68 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 h) q66 q67
                                     have q70 := @RankCircuits.Cash.Proof.left0 _ q2 _ _ _ _ _ q65 (@RankCircuits.Cash.Proof.azl ℝ q2 q26)
                                     have q71 := @RankCircuits.Cash.Proof.aj ℝ q2 q26 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                     have q72 := @RankCircuits.Cash.Proof.right0 _ q2 _ _ _ _ _ q70 q71
                                     have q74 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q75 := @RankCircuits.Cash.Proof.both _ q2 _ _ _ _ _ _ _ q24 q74 q55
                                     have q77 := fun (q1 : ¬h ≤ 1) => have q69 := (@RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ q68 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                       have q73 := (@RankCircuits.Cash.Proof.hadd _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q64 q69 q72 :);
                                       have q76 := (@RankCircuits.Cash.Proof.hadd _ q2 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q9 q73 q75 :); (@RankCircuits.Cash.Proof.hfalse _ q2 q76 :)
                                     exact Classical.byContradiction q77)) (interior_subset v),?_,?_,
    fun e => (g.pos_w.ne' e).elim⟩
  · intro p hp
    have h1 : p ∈ interior (A.sz (C.z i)).cone := by
      simpa using Sector.interior_add v hp.2
    refine interior_mono ?_ h1
    exact fun _ h => ⟨_,rfl,h⟩
  · intro p hp
    dsimp only [tint]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q9 := fun (q1 : ¬|p none - 1| ≤ 2 * C.q) => have q3 : (h : ℝ) ≤ C.q := ((And.right (And.right (And.right (And.right t)))) :); have q4 : (C.δ : ℝ) ≤ C.q := ((And.left (And.right t)) :);
       have q5 : ((2 * C.q) : ℝ) < (|p none - 1|) := ((not_le.mp q1) :); have q6 : ((|p none - 1|) : ℝ) ≤ (1 * h / 2) := ((cuff_vert hp) :); have q7 : (0 : ℝ) < C.δ := ((And.left t) :);
       (lt_irrefl _ (by linear_combination q3 + 3 * q4 + 2 * q5 + 2 * q6 + 3 * q7 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q9)

omit g in
lemma row (y : A.Y) :
    (∑ j : (C.chunk y).Lane, C.a h (C.idAt j)) =
      ∑ᶠ i : C.fiber y, C.a h i.1 := by
  rw [← finsum_eq_sum_of_fintype]
  exact finsum_comp_equiv (C.lane y) (f := fun i => C.a h i.1)

set_option maxHeartbeats 4000000 in
/-- Scalar rate requirement follows from Hop load. -/
lemma wet (y : A.Y) :
    (C.chunk y).Wet (C.facet h y).r C.q := by
  have t := g.tiny
  refine ⟨by (set_option backward.isDefEq.respectTransparency false in
              rename_i qi1
              have q6 := fun (q1 : ¬0 < C.q) => have q2 : (C.q : ℝ) ≤ 0 := ((not_lt.mp q1) :); have q3 : (0 : ℝ) < C.δ := ((And.left t) :); have q4 : (C.δ : ℝ) ≤ C.q := ((And.left (And.right t)) :);
                (lt_irrefl _ (by linear_combination q2 + q3 + q4 : (0 : ℝ) < 0) :)
              exact Classical.byContradiction q6),by (set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qi1
                                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                                      let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                      have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                      have q5 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                                                      have q6 := @RankCircuits.Cash.Proof.normPowOne _ q3 _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 10)
                                                      have q7 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                                      have q8 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q7 rfl
                                                      have q9 := @RankCircuits.Cash.Proof.powDouble _ q3 _ _ _ _ q6 q8
                                                      have q10 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q7 rfl
                                                      have q11 := @RankCircuits.Cash.Proof.powSucc _ q3 _ _ _ _ _ q9 (@RankCircuits.Cash.Proof.normNat ℝ q3 10) q10
                                                      have q12 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q7 rfl
                                                      have q13 := @RankCircuits.Cash.Proof.powDouble _ q3 _ _ _ _ q11 q12
                                                      have q14 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q7 rfl
                                                      have q15 := @RankCircuits.Cash.Proof.invConst _ q3 _ _ _ q13 q14
                                                      have q16 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q7 rfl
                                                      have q17 := @RankCircuits.Cash.Proof.normMul _ q3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q15 q16
                                                      let q18 := RankCircuits.Cash.Proof.pre C.q (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                      have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q20 := @RankCircuits.Cash.Proof.normNeg _ q3 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 C.q) q19
                                                      have q21 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q18)
                                                      have q22 := @RankCircuits.Cash.Proof.normSub _ q3 _ _ _ _ _ (Eq.trans q5 q17) q20 q21
                                                      have q23 := @RankCircuits.Cash.Proof.certify _ q3 RankCircuits.Cash.Proof.Kind.ge _ _ _ q22 (And.left (And.right (And.right t)))
                                                      have q24 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl
                                                      have q25 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨9999, 0, 999999⟩) rfl
                                                      have q26 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨1, 0, 0⟩) (⟨9999, 0, 999999⟩) (⟨9999, 0, 999999⟩) q7 rfl
                                                      have q27 := @RankCircuits.Cash.Proof.hmul _ q3 _ _ _ _ _ q24 q25 q26
                                                      have q28 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) q7 rfl
                                                      have q29 := @RankCircuits.Cash.Proof.invConst _ q3 _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 100) q28
                                                      have q30 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) q7 rfl
                                                      have q31 := @RankCircuits.Cash.Proof.normMul _ q3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q29 q30
                                                      have q32 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 1 100) q31
                                                      have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 99⟩) (⟨0, 1, 99⟩) rfl
                                                      have q34 := @RankCircuits.Cash.Proof.normNeg _ q3 _ _ _ q32 q33
                                                      have q35 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q18) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 99⟩ RankCircuits.Cash.Proof.eps)
                                                      have q36 := @RankCircuits.Cash.Proof.normSub _ q3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 C.q) q34 q35
                                                      have q38 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨9999, 0, 999999⟩) (⟨0, 1, 99⟩) (⟨0, 1, 999999⟩) rfl
                                                      have q39 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q18)
                                                      have q40 := @RankCircuits.Cash.Proof.right0 _ q3 _ _ _ _ _ q38 q39
                                                      have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) rfl
                                                      have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q44 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                                      have q45 := @RankCircuits.Cash.Proof.both _ q3 _ _ _ _ _ _ _ q42 q43 q44
                                                      have q47 := fun (q1 : ¬C.q ≤ 1 / 100) => have q37 := (@RankCircuits.Cash.Proof.certify _ q3 RankCircuits.Cash.Proof.Kind.gt _ _ _ q36 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                        have q41 := (@RankCircuits.Cash.Proof.hadd _ q3 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q27 q37 q40 :);
                                                        have q46 := (@RankCircuits.Cash.Proof.hadd _ q3 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q23 q41 q45 :); (@RankCircuits.Cash.Proof.hfalse _ q3 q46 :)
                                                      exact Classical.byContradiction q47),?_,fun _ => Or.inl ⟨rfl,rfl,fun i k => ?_⟩⟩
  · rintro (⟨i,j⟩|⟨k,i⟩)
    · change 0 < C.a h (C.idAt j)
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       let q3 := RankCircuits.Cash.Proof.pre C.q (nat_lit 1) RankCircuits.Cash.Proof.eps
       have q4 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q3) rfl
       have q5 := @RankCircuits.Cash.Proof.normMul _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 4) (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.q) q4
       have q6 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
       have q7 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ q5 q6
       have q8 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q3)
       have q9 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q7 q8
       have q10 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre h 1 RankCircuits.Cash.Proof.eps)
       have q11 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
       have q12 := @RankCircuits.Cash.Proof.preL _ q2 C.q _ _ _ 1 q10
       have q13 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) q12 rfl
       have q14 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre h 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre C.q 1
         (RankCircuits.Cash.Proof.pre h 1 RankCircuits.Cash.Proof.eps)))
       have q15 := @RankCircuits.Cash.Proof.mulL _ q2 _ _ _ _ _ _ q11 q13 q14
       have q16 := @RankCircuits.Cash.Proof.normMul _ q2 _ _ _ _ _ q9 (@RankCircuits.Cash.Proof.normAtom ℝ q2 h) q15
       have q17 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Sector.mass (C.K (idAt C j)))
       let q18 := RankCircuits.Cash.Proof.pre (Sector.mass (C.K (idAt C j))) (nat_lit 1) RankCircuits.Cash.Proof.eps
       have q19 := @RankCircuits.Cash.Proof.preL _ q2 h _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q18)
       have q20 := @RankCircuits.Cash.Proof.preL _ q2 C.q _ _ _ 1 q19
       have q21 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) q20 (@Eq.refl Bool true)
       have q22 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
       let q23 := RankCircuits.Cash.Proof.pre h (nat_lit 1) q18
       let q24 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q23
       let q25 := RankCircuits.Cash.Proof.pre C.q (nat_lit 1) q23
       let q26 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 4, d := nat_lit 0 } q25
       have q27 := @RankCircuits.Cash.Proof.mulL _ q2 _ _ _ _ _ _ q22 q21 (@RankCircuits.Cash.Proof.aj ℝ q2 q24 q26)
       have q28 := @RankCircuits.Cash.Proof.normMul _ q2 _ _ _ _ _ q16 q17 q27
       have q29 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q30 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q25 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
       have q31 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
       let q32 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q23
       let q33 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q25
       have q34 := @RankCircuits.Cash.Proof.both ℝ q2 q24 q26 q32 q33 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q29 q30 q31
       have q35 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ q28 q34
       have q36 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.node q32 q33)
       have q37 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q35 q36
       have q39 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
       have q40 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
       have q41 := @RankCircuits.Cash.Proof.normPowOne _ q2 _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 10)
       have q42 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
       have q43 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q42 rfl
       have q44 := @RankCircuits.Cash.Proof.powDouble _ q2 _ _ _ _ q41 q43
       have q45 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q42 rfl
       have q46 := @RankCircuits.Cash.Proof.powSucc _ q2 _ _ _ _ _ q44 (@RankCircuits.Cash.Proof.normNat ℝ q2 10) q45
       have q47 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q42 rfl
       have q48 := @RankCircuits.Cash.Proof.powDouble _ q2 _ _ _ _ q46 q47
       have q49 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q42 rfl
       have q50 := @RankCircuits.Cash.Proof.invConst _ q2 _ _ _ q48 q49
       have q51 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q42 rfl
       have q52 := @RankCircuits.Cash.Proof.normMul _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q50 q51
       have q53 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q54 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.q) q53
       have q55 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
       have q56 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (Eq.trans q40 q52) q54 q55
       have q57 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q56 (And.left (And.right (And.right t)))
       have q58 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1000000, 0, 0⟩) rfl
       have q59 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
       have q60 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q3) rfl
       have q61 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q3)
       have q62 := @RankCircuits.Cash.Proof.mulL _ q2 _ _ _ _ _ _ q59 q60 q61
       have q63 := @RankCircuits.Cash.Proof.hmul _ q2 _ _ _ _ _ q57 q58 q62
       let q64 := RankCircuits.Cash.Proof.pre C.δ (nat_lit 1) RankCircuits.Cash.Proof.eps
       have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q66 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.δ) q65
       have q67 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q64)
       have q68 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.q) q66 q67
       have q69 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q68 (And.left (And.right t))
       have q70 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨999996, 0, 0⟩) rfl
       have q71 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨999996, 0, 0⟩) (⟨999996, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q3) rfl
       have q72 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨0, 1, 0⟩) (⟨999996, 0, 0⟩) (⟨0, 999996, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q64) rfl
       have q73 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨999996, 0, 0⟩ q3) (RankCircuits.Cash.Proof.leaf ⟨0, 999996, 0⟩ q64)
       have q74 := @RankCircuits.Cash.Proof.mulL _ q2 _ _ _ _ _ _ q71 q72 q73
       have q75 := @RankCircuits.Cash.Proof.hmul _ q2 _ _ _ _ _ q69 q70 q74
       have q76 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q31
       have q77 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q64)
       have q78 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.δ) q76 q77
       have q79 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ q78 (And.left t)
       have q80 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨999996, 0, 0⟩) (⟨999996, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q64) rfl
       have q81 := @RankCircuits.Cash.Proof.hmul _ q2 _ _ _ _ _ q79 q70 q80
       have q82 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q64 (⟨0, 999996, 0⟩) (⟨999996, 0, 0⟩) rfl
       have q83 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨999996, 0, 0⟩ q3)
       have q84 := @RankCircuits.Cash.Proof.left1 _ q2 _ _ _ _ _ q82 q83
       have q85 := @RankCircuits.Cash.Proof.hadd _ q2 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q75 q81 q84
       have q86 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 q3 (⟨0, 1000000, 0⟩) (⟨999996, 0, 0⟩) (⟨0, 4, 0⟩) rfl
       have q87 := @RankCircuits.Cash.Proof.left1 _ q2 _ _ _ _ _ q86 q8
       have q88 := @RankCircuits.Cash.Proof.hadd _ q2 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q63 q85 q87
       have q89 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre h 1 RankCircuits.Cash.Proof.eps))
       have q90 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 h) q76 q89
       have q91 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ q90 (And.left (And.right (And.right (And.right t))))
       have q92 := @RankCircuits.Cash.Proof.hmul _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q88 q91 q15
       have q93 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q18)
       have q94 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ q17 q76 q93
       have q95 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ q94 (@Sector.mass_pos ι qi1 (C.K (idAt C j)))
       have q96 := @RankCircuits.Cash.Proof.hmul _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q92 q95 q27
       have q97 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q98 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q25 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
       have q99 := @RankCircuits.Cash.Proof.both ℝ q2 q32 q33 q24 q26 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q97 q98 q31
       have q101 := fun (q1 : ¬0 < a C h (idAt C j)) => have q38 := (@RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q37 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
         have q100 := (@RankCircuits.Cash.Proof.hadd ℝ q2 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.node q32 q33)
         (RankCircuits.Cash.Proof.node q24 q26) RankCircuits.Cash.Proof.z q38 q96 q99 :); (@RankCircuits.Cash.Proof.hfalse _ q2 q100 :)
       exact Classical.byContradiction q101)
    · change 0 < C.b h y
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       let q3 := RankCircuits.Cash.Proof.pre C.q 1 RankCircuits.Cash.Proof.eps
       have q4 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q3) rfl
       have q5 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 4) (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.q) q4
       have q6 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
       have q7 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q3)
       have q8 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q5 q6) q7
       have q9 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre h 1 RankCircuits.Cash.Proof.eps)
       have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
       have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (RankCircuits.Cash.Proof.preL C.q _ _ _ 1 q9) rfl
       have q12 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q10 q11 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       have q13 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q8 (@RankCircuits.Cash.Proof.normAtom ℝ q2 h) q12
       let q14 := C.δ⁻¹
       have q15 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre q14 1 RankCircuits.Cash.Proof.eps)
       have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL h _ _ _ 1 q15) rfl
       have q17 := RankCircuits.Cash.Proof.preL C.q _ _ _ 1 (RankCircuits.Cash.Proof.preL h _ _ _ 1 q15)
       have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) q17 rfl
       let q19 := RankCircuits.Cash.Proof.pre h 1 (RankCircuits.Cash.Proof.pre q14 1 RankCircuits.Cash.Proof.eps)
       let q20 := RankCircuits.Cash.Proof.pre C.q 1 q19
       have q21 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q19) (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q20)
       have q22 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q16 q18 q21
       have q23 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q13 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q14) q22
       have q24 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ _) q23
       have q25 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Sector.mass (A.sy y))
       have q26 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre (Sector.mass (A.sy y)) 1 RankCircuits.Cash.Proof.eps)
       have q27 := RankCircuits.Cash.Proof.preL h _ _ _ 1 (RankCircuits.Cash.Proof.preL q14 _ _ _ 1 q26)
       have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (RankCircuits.Cash.Proof.preL C.q _ _ _ 1 q27) rfl
       have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
       let q30 := RankCircuits.Cash.Proof.pre h 1 (RankCircuits.Cash.Proof.pre q14 1 (RankCircuits.Cash.Proof.pre (Sector.mass (A.sy y)) 1 RankCircuits.Cash.Proof.eps))
       let q31 := RankCircuits.Cash.Proof.pre C.q 1 q30
       let q32 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q31
       let q33 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q30
       have q34 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q28 q29 (@RankCircuits.Cash.Proof.ajs ℝ q2 q32 q33)
       have q35 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q24 q25 q34
       have q36 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q31 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
       have q38 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
       have q39 := @RankCircuits.Cash.Proof.both ℝ _ q33 q32 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q30) (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q31) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q36 q37 q38
       have q40 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q35 q39) (@RankCircuits.Cash.Proof.azl ℝ _ _)
       have q42 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
       have q43 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
       have q44 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 10)
       have q45 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
       have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q45 rfl
       have q47 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q44 q46
       have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q45 rfl
       have q49 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q47 (@RankCircuits.Cash.Proof.normNat ℝ q2 10) q48
       have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q45 rfl
       have q51 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q49 q50
       have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q45 rfl
       have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q45 rfl
       have q54 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) (RankCircuits.Cash.Proof.invConst _ _ _ q51 q52) q53
       have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q56 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.q) q55
       have q57 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
       have q58 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q43 q54) q56 q57
       have q59 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q58 (And.left (And.right (And.right t)))
       have q60 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1000000, 0, 0⟩) rfl
       have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
       have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q3) rfl
       have q63 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q3)
       have q64 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q61 q62 q63
       have q65 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q59 q60 q64
       have q66 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q38
       let q67 := RankCircuits.Cash.Proof.pre C.δ 1 RankCircuits.Cash.Proof.eps
       have q68 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q67)
       have q69 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.δ) q66 q68
       have q70 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q69 (And.left t)
       have q71 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨999996, 0, 0⟩) rfl
       have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999996, 0, 0⟩) (⟨999996, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q67) rfl
       have q73 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q70 q71 q72
       have q74 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q65 q73 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
         (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
       have q75 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q76 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.δ) q75
       let q77 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q67
       have q78 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3) q77
       have q79 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 C.q) q76 q78
       have q80 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q79 (And.left (And.right t))
       have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨999996, 0, 0⟩) (⟨0, 999996, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q67) rfl
       have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999996, 0, 0⟩) (⟨999996, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q3) rfl
       have q83 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 999996, 0⟩ q67) (RankCircuits.Cash.Proof.leaf ⟨999996, 0, 0⟩ q3)
       have q84 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q81 q82 q83
       have q85 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q80 q71 q84
       have q86 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q74 q85 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
         (@RankCircuits.Cash.Proof.cLeaf ℝ _ q67 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aLeaf ℝ _ q3 _ _ _ rfl) q7)
       have q87 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre h 1 RankCircuits.Cash.Proof.eps))
       have q88 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 h) q66 q87
       have q89 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q88 (And.left (And.right (And.right (And.right t))))
       have q90 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q86 q89 q12
       have q93 := fun (q91 : 0 < q14) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q14 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q14)
         (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q38) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q91
       have q95 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q76 (@RankCircuits.Cash.Proof.azl ℝ q2 q77)
       have q97 := fun (q94 : C.δ ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q95 q94
       have q98 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q2 C.δ)
       have q100 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q102 := fun (q99 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q77) => have q101 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q99 q70 q100 :); (RankCircuits.Cash.Proof.hfalse q101 :)
       have q103 := Or.resolve_right (Or.imp q93 q97 (And.left (And.right q98))) q102
       have q104 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q90 q103 q22
       have q105 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 3⟩) rfl
       have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q20) (@Eq.refl Bool true)
       have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q19) rfl
       have q108 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q20) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ q19)
       have q109 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q106 q107 q108
       have q110 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q104 q105 q109
       have q111 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ q25 q66 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@Sector.mass_pos ι qi1 (A.sy y))
       have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL C.q _ _ _ 1 q27) rfl
       have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) q27 rfl
       let q114 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q31
       let q115 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ q30
       have q116 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q112 q113 (@RankCircuits.Cash.Proof.ajs ℝ q2 q114 q115)
       have q117 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q110 q111 q116
       have q118 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl
       have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q30) (@Eq.refl Bool true)
       have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q31) (@Eq.refl Bool true)
       have q121 := @RankCircuits.Cash.Proof.mulL ℝ _ q115 q114 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ RankCircuits.Cash.Proof.eps) q33 q32 (RankCircuits.Cash.Proof.node q33 q32) q119 q120 (@RankCircuits.Cash.Proof.aj ℝ q2 q33 q32)
       have q122 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q117 q118 q121
       have q124 := fun (q1 : ¬0 < b C h y) => have q41 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q40 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
         have q123 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q41 q122 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q33 q32 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q30 _ _ (@Eq.refl Bool true))
         (@RankCircuits.Cash.Proof.cLeaf ℝ _ q31 _ _ (@Eq.refl Bool true)) q38) :); (RankCircuits.Cash.Proof.hfalse q123 :)
       exact Classical.byContradiction q124)
  · change (∑ j : (C.chunk y).Lane, C.a h (C.idAt j)) ≤ _ * C.b h y
    rw [row]
    unfold a
    rw [← mul_finsum]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     let q3 := ∑ᶠ (a : fiber C y), Sector.mass (C.K a.val)
     let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q6 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
     have q7 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 10)
     have q8 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
     have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q8 rfl
     have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q8 rfl
     have q11 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q7 q9) (@RankCircuits.Cash.Proof.normNat ℝ q4 10) q10
     have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q8 rfl
     have q13 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q11 q12
     have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q8 rfl
     have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q8 rfl
     have q16 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) (RankCircuits.Cash.Proof.invConst _ _ _ q13 q14) q15
     let q17 := RankCircuits.Cash.Proof.pre C.q 1 RankCircuits.Cash.Proof.eps
     have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q19 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 C.q) q18
     have q20 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
     have q21 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q6 q16) q19 q20
     have q22 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q21 (And.left (And.right (And.right t)))
     have q23 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000000, 0, 0⟩) rfl
     have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
     have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q17) rfl
     have q26 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q17)
     have q27 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q24 q25 q26
     have q28 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q22 q23 q27
     have q29 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
     have q30 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q29
     let q31 := RankCircuits.Cash.Proof.pre C.δ 1 RankCircuits.Cash.Proof.eps
     have q32 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q31)
     have q33 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 C.δ) q30 q32
     have q34 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q33 (And.left t)
     have q35 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨999996, 0, 0⟩) rfl
     have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999996, 0, 0⟩) (⟨999996, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q31) rfl
     have q37 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q34 q35 q36
     have q38 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q28 q37 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q40 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 C.δ) q39
     let q41 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q31
     have q42 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17) q41
     have q43 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 C.q) q40 q42
     have q44 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q43 (And.left (And.right t))
     have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨999996, 0, 0⟩) (⟨0, 999996, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q31) rfl
     have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999996, 0, 0⟩) (⟨999996, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q17) rfl
     have q47 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 999996, 0⟩ q31) (RankCircuits.Cash.Proof.leaf ⟨999996, 0, 0⟩ q17)
     have q48 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q45 q46 q47
     have q49 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q44 q35 q48
     have q50 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q31 (⟨999996, 0, 0⟩) (⟨0, 999996, 0⟩) rfl
     have q51 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q52 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q17 (⟨0, 1000000, 0⟩) (⟨999996, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q53 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q17)
     have q54 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q50 q51) q52 q53
     have q55 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q38 q49 q54
     have q56 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre h 1 RankCircuits.Cash.Proof.eps))
     have q57 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 h) q30 q56
     have q58 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q57 (And.left (And.right (And.right (And.right t))))
     have q59 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre h 1 RankCircuits.Cash.Proof.eps)
     have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
     have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (RankCircuits.Cash.Proof.preL C.q _ _ _ 1 q59) rfl
     have q62 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q60 q61 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q63 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q55 q58 q62
     have q64 := @RankCircuits.Cash.Rules.div_rule ℝ q4 (C.q * Sector.mass (A.sy y)) C.δ
     have q65 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Sector.mass (A.sy y))
     let q66 := RankCircuits.Cash.Proof.pre (Sector.mass (A.sy y)) 1 RankCircuits.Cash.Proof.eps
     have q67 := RankCircuits.Cash.Proof.preL C.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q66)
     have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
     have q69 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 C.q) q65 q68
     let q70 := C.δ⁻¹
     have q71 := RankCircuits.Cash.Proof.preR q70 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q66)
     have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL C.q _ _ _ 1 q71) (@Eq.refl Bool true)
     have q73 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q69 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q70) q72
     let q74 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
     have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q74) (@Eq.refl Bool true)
     have q76 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q75
     have q77 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q78 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q64 q73) (RankCircuits.Cash.Proof.normNeg _ _ _ q76 q77) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q79 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q78 (Valid.load (cert g) y)
     let q80 := RankCircuits.Cash.Proof.pre q70 1 q66
     have q81 := RankCircuits.Cash.Proof.preL h _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q80)
     have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR C.q _ _ _ 1 q81) (@Eq.refl Bool true)
     have q83 := RankCircuits.Cash.Proof.preL h _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q74)
     have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q83 rfl
     let q85 := RankCircuits.Cash.Proof.pre h 1 q74
     let q86 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q85
     let q87 := RankCircuits.Cash.Proof.pre h 1 q80
     let q88 := RankCircuits.Cash.Proof.pre C.q 1 q87
     let q89 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q88
     have q90 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q84 q82 (@RankCircuits.Cash.Proof.aj ℝ q4 q86 q89)
     have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (RankCircuits.Cash.Proof.preL C.q _ _ _ 1 q83) (@Eq.refl Bool true)
     have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (RankCircuits.Cash.Proof.preB C.q _ _ _ 1 1 q81) (@Eq.refl Bool true)
     let q93 := RankCircuits.Cash.Proof.pre C.q 1 q85
     let q94 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q93
     let q95 := RankCircuits.Cash.Proof.pre C.q 2 q87
     let q96 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q95
     have q97 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q91 q92 (@RankCircuits.Cash.Proof.ajs ℝ q4 q94 q96)
     have q98 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q86 q96) (RankCircuits.Cash.Proof.node q89 q94)
     have q99 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q86 q96) (@RankCircuits.Cash.Proof.aj ℝ q4 q89 q94) q98
     have q100 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q90 q97 q99
     have q101 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q63 q79 q100
     have q104 := fun (q102 : 0 < q70) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q70 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q70)
       (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q29) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q102
     have q106 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q40 (@RankCircuits.Cash.Proof.azl ℝ q4 q41)
     have q108 := fun (q105 : C.δ ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q106 q105
     have q109 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q4 C.δ)
     have q111 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q113 := fun (q110 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q41) => have q112 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q110 q34 q111 :); (RankCircuits.Cash.Proof.hfalse q112 :)
     have q114 := Or.resolve_right (Or.imp q104 q108 (And.left (And.right q109))) q113
     have q115 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre q70 1 RankCircuits.Cash.Proof.eps)
     have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL h _ _ _ 1 q115) rfl
     have q117 := RankCircuits.Cash.Proof.preL C.q _ _ _ 1 (RankCircuits.Cash.Proof.preL h _ _ _ 1 q115)
     have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) q117 rfl
     let q119 := RankCircuits.Cash.Proof.pre h 1 (RankCircuits.Cash.Proof.pre q70 1 RankCircuits.Cash.Proof.eps)
     let q120 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q119
     let q121 := RankCircuits.Cash.Proof.pre C.q 1 q119
     let q122 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q121
     have q123 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q116 q118 (@RankCircuits.Cash.Proof.ajs ℝ q4 q120 q122)
     have q124 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q63 q114 q123
     have q125 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 3⟩) rfl
     have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q121) (@Eq.refl Bool true)
     have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q119) rfl
     have q128 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q121) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ q119)
     have q129 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q126 q127 q128
     have q130 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q124 q125 q129
     have q131 := RankCircuits.Cash.Proof.preL q70 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q66)
     have q132 := @RankCircuits.Cash.Proof.preL ℝ _ C.q q119 q66 q87 1 (RankCircuits.Cash.Proof.preL h _ _ _ 1 q131)
     have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q132 (@Eq.refl Bool true)
     have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (RankCircuits.Cash.Proof.preL h _ _ _ 1 q131) rfl
     let q135 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q88
     have q136 := @RankCircuits.Cash.Proof.ajs ℝ q4 q135 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ q87)
     have q137 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q133 q134 q136
     have q138 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ q65 q30 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@Sector.mass_pos ι qi1 (A.sy y))
     have q139 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q130 q138 q137
     have q140 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl
     have q141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q87) (@Eq.refl Bool true)
     have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q88) (@Eq.refl Bool true)
     let q143 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q87
     let q144 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q88
     have q145 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q141 q142 (@RankCircuits.Cash.Proof.aj ℝ q4 q143 q144)
     have q146 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q139 q140 q145
     have q147 := @RankCircuits.Cash.Proof.preL ℝ _ C.q RankCircuits.Cash.Proof.eps q87 q87 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q87)
     have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q147 (@Eq.refl Bool true)
     have q149 := RankCircuits.Cash.Proof.preB C.q _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q87)
     have q150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) q149 (@Eq.refl Bool true)
     have q151 := @RankCircuits.Cash.Proof.mulR ℝ _ q143 q144 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17) q89 q96 (RankCircuits.Cash.Proof.node q96 q89) q148 q150 (@RankCircuits.Cash.Proof.ajs ℝ q4 q89 q96)
     have q152 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ _ _ _ q34 q44 (@RankCircuits.Cash.Proof.right0 ℝ _ q41 _ _ _ _ q39
       (@RankCircuits.Cash.Proof.azl ℝ _ _))) q146 q151
     have q153 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨3, 0, 0⟩) rfl
     have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨3, 0, 0⟩) (⟨0, 12, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q95) (@Eq.refl Bool true)
     have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q88) rfl
     let q156 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ q88
     have q157 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 12, 0⟩ q95) q156
     have q158 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q154 q155 q157
     have q159 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q152 q153 q158
     have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q17) rfl
     have q161 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 4) (@RankCircuits.Cash.Proof.normAtom ℝ q4 C.q) q160
     have q162 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q17 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q163 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q161 q162) q53
     have q164 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q163 (@RankCircuits.Cash.Proof.normAtom ℝ q4 h) q62
     have q165 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 rfl
     have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (RankCircuits.Cash.Proof.preL C.q _ _ _ 1 q83) rfl
     let q167 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q85
     let q168 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q93
     have q169 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q165 q166 (@RankCircuits.Cash.Proof.aj ℝ q4 q167 q168)
     have q170 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q164 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q169
     have q171 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ _ _ _) (@RankCircuits.Cash.Proof.normMul ℝ _ _ q70 _ _ _ q164 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q70) q123)
     have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) q132 rfl
     have q173 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL h _ _ _ 1 q131) rfl
     have q174 := @RankCircuits.Cash.Proof.mulL ℝ _ q122 q120 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q66) q144 q143 (RankCircuits.Cash.Proof.node q143 q144) q172 q173 (@RankCircuits.Cash.Proof.ajs ℝ q4 q144 q143)
     have q175 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q171 q65 q174
     have q176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q147 rfl
     have q177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 16, 0⟩) q149 rfl
     let q178 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q88
     let q179 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q95
     have q180 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q176 q177 (@RankCircuits.Cash.Proof.ajs ℝ q4 q178 q179)
     have q181 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q161 q175 q180
     have q182 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q95 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
     have q183 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q88 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q184 := @RankCircuits.Cash.Proof.both ℝ _ q179 q178 (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q95) q144 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q182 q183 q29
     have q185 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q170 (RankCircuits.Cash.Proof.normNeg _ _ _ q181 q184) (@RankCircuits.Cash.Proof.both ℝ _ q167 q168 _ q144 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q167 _)
       (@RankCircuits.Cash.Proof.ajs ℝ _ q168 q144) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q187 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q95 (⟨0, 12, 0⟩) (⟨16, 0, 0⟩) (⟨4, 0, 0⟩) rfl
     let q188 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q95
     have q189 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q187 (@RankCircuits.Cash.Proof.aj ℝ q4 q167 q188)
     have q190 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q88 (⟨3, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 1, 0⟩) rfl
     let q191 := RankCircuits.Cash.Proof.node q135 q168
     have q192 := @RankCircuits.Cash.Proof.right0 ℝ _ q144 q168 q156 q135 q191 q190 (@RankCircuits.Cash.Proof.aj ℝ q4 q135 q168)
     have q193 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q167 q188) q191
     have q194 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q189 q192 q193
     have q197 := fun (q1 : ¬(1 - 4 * C.q) * h * q3 ≤ 4 * C.q * b C h y) => have q186 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q185 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q195 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q159 q186 q194 :); have q196 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q101 q195
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q191 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q86 q96 q167 q188 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q85 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q95 _ _
       (@Eq.refl Bool true)) q29) (@RankCircuits.Cash.Proof.both ℝ _ q89 q94 q135 q168 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q88 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q93 _ _ (@Eq.refl Bool true)) q29) q29) :);
       (RankCircuits.Cash.Proof.hfalse q196 :)
     exact Classical.byContradiction q197)

omit g in
lemma location {y : A.Y} (j : (C.chunk y).Lane) :
    C.y (C.idAt j) = y := (C.lane y j).property

lemma facet_good (y : A.Y) :
    (C.facet h y).Good (C.tint h) := by
  refine ⟨g.wet y,fun _ _ => g.gx _,fun _ _ => g.gy _,fun _ _ => g.gz _,?_,?_⟩
  · intro _ _ j
    have e := g.cert.match_edge (C.idAt (y := y) j)
    rw [location] at e
    exact e
  · intro _ _ j p hp r hr
    have m := g.mix (C.idAt (y := y) j) p hp r
    rw [location] at m
    exact ⟨m hr,zero_add _,zero_add _⟩

end Works
end Hop.Cert
end OAI.NumberTheory.EllipticRank.Apex
