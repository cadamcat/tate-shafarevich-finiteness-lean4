-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Tints
public import OAI.NumberTheory.EllipticRank.Apex.Prism.Rect

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace ACT
variable {G : Grouping A} {s : Spec ι} {B : Block G}

def Spec.tint (s : Spec ι) : Tint := ⟨s.q,s.h,s.δ,0⟩

omit [Fintype ι] in
lemma Spec.Valid.tint (g : s.Valid) : s.tint.Good :=
  ⟨g.h_pos,g.h_le,g.δ_pos,(show s.δ ≤ s.q by (set_option backward.isDefEq.respectTransparency false in
                                              have q2 := And.left (And.right (And.right (And.right (cashbox g))))
                                              let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                              let q4 := RankCircuits.Cash.Proof.pre s.h (nat_lit 1) RankCircuits.Cash.Proof.eps
                                              have q5 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q6 := @RankCircuits.Cash.Proof.normNeg _ q3 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 s.h) q5
                                              let q7 := RankCircuits.Cash.Proof.pre s.q (nat_lit 1) RankCircuits.Cash.Proof.eps
                                              have q8 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                              have q9 := @RankCircuits.Cash.Proof.normSub _ q3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 s.q) q6 q8
                                              have q10 := @RankCircuits.Cash.Proof.certify _ q3 RankCircuits.Cash.Proof.Kind.ge _ _ _ q9 q2
                                              have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                              have q12 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                                              have q13 := @RankCircuits.Cash.Proof.normPowOne _ q3 _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 10)
                                              have q14 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                              have q15 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q14 rfl
                                              have q16 := @RankCircuits.Cash.Proof.powDouble _ q3 _ _ _ _ q13 q15
                                              have q17 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q14 rfl
                                              have q18 := @RankCircuits.Cash.Proof.powSucc _ q3 _ _ _ _ _ q16 (@RankCircuits.Cash.Proof.normNat ℝ q3 10) q17
                                              have q19 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q14 rfl
                                              have q20 := @RankCircuits.Cash.Proof.powDouble _ q3 _ _ _ _ q18 q19
                                              have q21 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q14 rfl
                                              have q22 := @RankCircuits.Cash.Proof.invConst _ q3 _ _ _ q20 q21
                                              have q23 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q14 rfl
                                              have q24 := @RankCircuits.Cash.Proof.normMul _ q3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q22 q23
                                              have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q26 := @RankCircuits.Cash.Proof.normNeg _ q3 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 s.q) q25
                                              let q27 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q7
                                              have q28 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) q27
                                              have q29 := @RankCircuits.Cash.Proof.normSub _ q3 _ _ _ _ _ (Eq.trans q12 q24) q26 q28
                                              have q30 := @RankCircuits.Cash.Proof.certify _ q3 RankCircuits.Cash.Proof.Kind.ge _ _ _ q29 (And.left (And.right (cashbox g)))
                                              have q31 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1000000, 0, 0⟩) rfl
                                              have q32 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                                              have q33 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q7) rfl
                                              let q34 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1000000, d := nat_lit 0 } q7
                                              have q35 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q34
                                              have q36 := @RankCircuits.Cash.Proof.mulL _ q3 _ _ _ _ _ _ q32 q33 q35
                                              have q37 := @RankCircuits.Cash.Proof.hmul _ q3 _ _ _ _ _ q30 q31 q36
                                              have q38 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                              have q39 := @RankCircuits.Cash.Proof.normNeg _ q3 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q38
                                              let q40 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q4
                                              have q41 := @RankCircuits.Cash.Proof.normSub _ q3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 s.h) q39 (@RankCircuits.Cash.Proof.azr ℝ q3 q40)
                                              have q42 := @RankCircuits.Cash.Proof.certify _ q3 RankCircuits.Cash.Proof.Kind.gt _ _ _ q41 (And.left (And.right (And.right (cashbox g))))
                                              have q43 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q3 q4) rfl
                                              have q44 := @RankCircuits.Cash.Proof.preL _ q3 s.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q3 q4)
                                              have q45 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) q44 rfl
                                              let q46 := RankCircuits.Cash.Proof.pre s.q (nat_lit 1) q4
                                              let q47 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1000000, d := nat_lit 0 } q46
                                              have q48 := @RankCircuits.Cash.Proof.mulL _ q3 _ _ _ _ _ _ q43 q45 (@RankCircuits.Cash.Proof.aj ℝ q3 q40 q47)
                                              have q49 := @RankCircuits.Cash.Proof.hmul _ q3 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q37 q42 q48
                                              let q50 := RankCircuits.Cash.Proof.pre s.δ (nat_lit 1) RankCircuits.Cash.Proof.eps
                                              have q51 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q50) q27
                                              have q52 := @RankCircuits.Cash.Proof.normSub _ q3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 s.δ) q26 q51
                                              have q54 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q50) rfl
                                              let q55 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1000000, n := nat_lit 0, d := nat_lit 0 } q50
                                              have q56 := @RankCircuits.Cash.Proof.mulL _ q3 _ _ _ _ _ _ q54 q33 (@RankCircuits.Cash.Proof.aj ℝ q3 q55 q34)
                                              let q58 := RankCircuits.Cash.Proof.node q40 q55
                                              let q59 := RankCircuits.Cash.Proof.node q47 q34
                                              have q60 := @RankCircuits.Cash.Proof.both _ q3 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q40 q55) (@RankCircuits.Cash.Proof.aj ℝ q3 q47 q34) (@RankCircuits.Cash.Proof.aj ℝ q3 q58 q59)
                                              have q62 := And.right (And.right (And.right (And.right (cashbox g))))
                                              have q63 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q64 := @RankCircuits.Cash.Proof.normNeg _ q3 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 s.δ) q63
                                              have q65 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
                                              have q66 := @RankCircuits.Cash.Proof.normMul _ q3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 s.q) (@RankCircuits.Cash.Proof.normAtom ℝ q3 s.h) q65
                                              have q67 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q46) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50)
                                              have q68 := @RankCircuits.Cash.Proof.normSub _ q3 _ _ _ _ _ q66 q64 q67
                                              have q69 := @RankCircuits.Cash.Proof.certify _ q3 RankCircuits.Cash.Proof.Kind.ge _ _ _ q68 (And.left (And.right q62))
                                              have q70 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q50) rfl
                                              have q71 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q46) rfl
                                              let q72 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1000000, d := nat_lit 0 } q50
                                              let q73 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1000000, n := nat_lit 0, d := nat_lit 0 } q46
                                              have q74 := @RankCircuits.Cash.Proof.mulL _ q3 _ _ _ _ _ _ q70 q71 (@RankCircuits.Cash.Proof.aj ℝ q3 q72 q73)
                                              have q75 := @RankCircuits.Cash.Proof.hmul _ q3 _ _ _ _ _ q69 q31 q74
                                              have q76 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
                                              have q77 := @RankCircuits.Cash.Proof.normSub _ q3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 s.q) q39 q76
                                              have q78 := @RankCircuits.Cash.Proof.certify _ q3 RankCircuits.Cash.Proof.Kind.gt _ _ _ q77 (And.left (cashbox g))
                                              have q79 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨999999, 0, 0⟩) rfl
                                              have q80 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨1, 0, 0⟩) (⟨999999, 0, 0⟩) (⟨999999, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q7) rfl
                                              have q81 := @RankCircuits.Cash.Proof.hmul _ q3 _ _ _ _ _ q78 q79 q80
                                              have q82 := @RankCircuits.Cash.Proof.aj ℝ q3 q73 (RankCircuits.Cash.Proof.leaf ⟨999999, 0, 0⟩ q7)
                                              let q83 := RankCircuits.Cash.Proof.node q73 (RankCircuits.Cash.Proof.leaf { p := nat_lit 999999, n := nat_lit 0, d := nat_lit 0 } q7)
                                              have q84 := @RankCircuits.Cash.Proof.left1 _ q3 _ _ _ _ _ q82 (@RankCircuits.Cash.Proof.aj ℝ q3 q72 q83)
                                              have q85 := @RankCircuits.Cash.Proof.hadd _ q3 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q75 q81 q84
                                              have q86 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q50 (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                              have q87 := @RankCircuits.Cash.Proof.left1 _ q3 _ _ _ _ _ q86 (@RankCircuits.Cash.Proof.azr ℝ q3 q40)
                                              have q88 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q46 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                              have q89 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q7 (⟨0, 1000000, 0⟩) (⟨999999, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q90 := @RankCircuits.Cash.Proof.both _ q3 _ _ _ _ _ _ _ q88 q89 (@RankCircuits.Cash.Proof.azl ℝ q3 q27)
                                              have q91 := @RankCircuits.Cash.Proof.both ℝ q3 q58 q59 q72 q83 q40 q27 (RankCircuits.Cash.Proof.node q40 q27) q87 q90 (@RankCircuits.Cash.Proof.aj ℝ q3 q40 q27)
                                              have q93 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q94 := @RankCircuits.Cash.Proof.both _ q3 _ _ _ _ _ _ _ q93 q25 q38
                                              have q96 := fun (q1 : ¬s.δ ≤ s.q) => have q53 := (@RankCircuits.Cash.Proof.certify _ q3 RankCircuits.Cash.Proof.Kind.gt _ _ _ q52 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                have q57 := (@RankCircuits.Cash.Proof.hmul _ q3 _ _ _ _ _ q53 q31 q56 :);
                                                have q61 := (@RankCircuits.Cash.Proof.hadd _ q3 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q49 q57 q60 :);
                                                have q92 := (@RankCircuits.Cash.Proof.hadd _ q3 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q61 q85 q91 :);
                                                have q95 := (@RankCircuits.Cash.Proof.hadd _ q3 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q10 q92 q94 :); (@RankCircuits.Cash.Proof.hfalse _ q3 q95 :)
                                              exact Classical.byContradiction q96)),
    g.q_le,le_rfl,fun _ => g.δ_le⟩

namespace Grid
variable (L : Grid s B)

def α := (1-s.q)*dens ι B.Rx * ∏ k, L.wx k
def β := (1-s.q)*dens ι B.Ry * ∏ k, L.wy k

def chunk : Chunk := ⟨L.l,L.m,Nat.card B.J⟩
def lane : L.chunk.Lane ≃ B.J := (Finite.equivFin _).symm

variable (a : L.Key)

def x (i : B.I) (j : B.J) : Spot ι G.X :=
  ⟨L.X a j,B.x i j,B.fx i j,L.sx a j⟩
def y (r : B.R) (i : B.I) : Spot ι G.Y :=
  ⟨L.Y a,B.y r i,B.fy r i,L.sy a⟩
def z (r : B.R) (j : B.J) : Spot ι G.Z :=
  ⟨L.Z a j,B.z r j,B.fz r j,L.sz a j⟩

/-- Rectangular facet indexed by joint palette color. Uses one labeled
column batch, one labeled row batch, and the original lanes. -/
def facet : Facet G where
  c := L.chunk
  r := Sum.elim (fun _ => L.α) (fun _ => L.β)
  χ := B.χ
  x i j := L.x a (L.column a i) (L.lane j)
  y r i := L.y a (L.line a r) (L.column a i)
  z r j := L.z a (L.line a r) (L.lane j)

namespace Good

variable {L} (g : L.Good)
include g

lemma gx (i j) : Facet.GoodX G s.tint B.χ L.α (L.x a i j) := by
  have small := g.spec.cashbox
  have rig p (hp : p ∈ L.X a j) := g.x_dom hp none
  simp_rw [g.block.C_none,g.block.w_none] at rig
  have hi p (hp : p ∈ L.X a j) : 1/2 < p none := by (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     have q3 := And.left (And.right (And.right (And.right small)))
                                                     let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                     let q5 := RankCircuits.Cash.Proof.pre s.h (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                     have q6 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q7 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 s.h) q6
                                                     let q8 := RankCircuits.Cash.Proof.pre s.q (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                     have q9 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                                     have q10 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 s.q) q7 q9
                                                     have q11 := @RankCircuits.Cash.Proof.certify _ q4 RankCircuits.Cash.Proof.Kind.ge _ _ _ q10 q3
                                                     have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                     have q13 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                                                     have q14 := @RankCircuits.Cash.Proof.normPowOne _ q4 _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 10)
                                                     have q15 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                                     have q16 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q15 rfl
                                                     have q17 := @RankCircuits.Cash.Proof.powDouble _ q4 _ _ _ _ q14 q16
                                                     have q18 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q15 rfl
                                                     have q19 := @RankCircuits.Cash.Proof.powSucc _ q4 _ _ _ _ _ q17 (@RankCircuits.Cash.Proof.normNat ℝ q4 10) q18
                                                     have q20 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q15 rfl
                                                     have q21 := @RankCircuits.Cash.Proof.powDouble _ q4 _ _ _ _ q19 q20
                                                     have q22 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q15 rfl
                                                     have q23 := @RankCircuits.Cash.Proof.invConst _ q4 _ _ _ q21 q22
                                                     have q24 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q15 rfl
                                                     have q25 := @RankCircuits.Cash.Proof.normMul _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q23 q24
                                                     have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q27 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 s.q) q26
                                                     let q28 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q8
                                                     have q29 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) q28
                                                     have q30 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ (Eq.trans q13 q25) q27 q29
                                                     have q31 := @RankCircuits.Cash.Proof.certify _ q4 RankCircuits.Cash.Proof.Kind.ge _ _ _ q30 (And.left (And.right small))
                                                     have q32 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000000, 0, 0⟩) rfl
                                                     have q33 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                                                     have q34 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                                                     let q35 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1000000, d := nat_lit 0 } q8
                                                     have q36 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q35
                                                     have q37 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q33 q34 q36
                                                     have q38 := @RankCircuits.Cash.Proof.hmul _ q4 _ _ _ _ _ q31 q32 q37
                                                     have q39 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q15 rfl
                                                     have q40 := @RankCircuits.Cash.Proof.invConst _ q4 _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q39
                                                     have q41 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q5) rfl
                                                     have q42 := @RankCircuits.Cash.Proof.normMul _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 s.h) q40 q41
                                                     have q43 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 s.h 2) q42
                                                     let q44 := p none - 1
                                                     let q45 := RankCircuits.Cash.Proof.pre |q44| (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                     have q46 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q47 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (|q44|)) q46
                                                     have q48 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q5) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q45)
                                                     have q49 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ q43 q47 q48
                                                     have q50 := @RankCircuits.Cash.Proof.certify _ q4 RankCircuits.Cash.Proof.Kind.ge _ _ _ q49 (rig _ hp)
                                                     have q51 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
                                                     have q52 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q5) rfl
                                                     have q53 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q45) (@Eq.refl Bool true)
                                                     let q54 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q5
                                                     let q55 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q45
                                                     have q56 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q52 q53 (@RankCircuits.Cash.Proof.aj ℝ q4 q54 q55)
                                                     have q57 := @RankCircuits.Cash.Proof.hmul _ q4 _ _ _ _ _ q50 q51 q56
                                                     have q58 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q54
                                                     let q59 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q54
                                                     have q60 := @RankCircuits.Cash.Proof.right0 _ q4 _ _ _ _ _ q58 (@RankCircuits.Cash.Proof.aj ℝ q4 q59 q55)
                                                     have q61 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q59 q55) q35
                                                     have q62 := @RankCircuits.Cash.Proof.left0 _ q4 _ _ _ _ _ q60 q61
                                                     have q63 := @RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q38 q57 q62
                                                     have q64 := @RankCircuits.Cash.Proof.invConst _ q4 _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q39
                                                     have q65 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q15 rfl
                                                     have q66 := @RankCircuits.Cash.Proof.normMul _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q64 q65
                                                     have q67 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 1 2) q66
                                                     let q68 := RankCircuits.Cash.Proof.pre (p none) (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                     have q69 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q70 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (p none)) q69
                                                     have q71 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q68)
                                                     have q72 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ q67 q70 q71
                                                     have q74 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                                                     have q75 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q68) rfl
                                                     let q76 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q68
                                                     have q77 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q76
                                                     have q78 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q74 q75 q77
                                                     have q80 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                     have q81 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q54
                                                     have q82 := @RankCircuits.Cash.Proof.left0 _ q4 _ _ _ _ _ q80 q81
                                                     let q83 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q54
                                                     have q84 := @RankCircuits.Cash.Proof.left0 _ q4 _ _ _ _ _ q82 (@RankCircuits.Cash.Proof.aj ℝ q4 q83 q55)
                                                     let q85 := RankCircuits.Cash.Proof.node q83 q55
                                                     let q86 := RankCircuits.Cash.Proof.node q76 q35
                                                     have q87 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q84 (@RankCircuits.Cash.Proof.ajs ℝ q4 q35 q76) (@RankCircuits.Cash.Proof.aj ℝ q4 q85 q86)
                                                     have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q90 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                                     have q91 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q89 q69 q90
                                                     have q92 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q93 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q92
                                                     have q94 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q68) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                     have q95 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (p none)) q93 q94
                                                     have q96 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ q95 q91
                                                     have q97 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q98 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q92 q97 q90
                                                     have q99 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ q96 q98
                                                     let q100 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q45
                                                     have q101 := @RankCircuits.Cash.Proof.ajs ℝ q4 q100 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                     have q102 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q100) (RankCircuits.Cash.Proof.leaf
                                                       ⟨1, 0, 0⟩ q68)
                                                     have q103 := @RankCircuits.Cash.Proof.right0 _ q4 _ _ _ _ _ q101 q102
                                                     have q104 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (|q44|)) q99 q103
                                                     have q105 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q4 q44)
                                                     have q106 := @RankCircuits.Cash.Proof.certify _ q4 RankCircuits.Cash.Proof.Kind.ge _ _ _ q104 (And.left (And.right q105))
                                                     have q107 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q68) rfl
                                                     have q108 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q15 rfl
                                                     have q109 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q45) rfl
                                                     let q110 := RankCircuits.Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q45
                                                     have q111 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q110
                                                     have q112 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q108 q109 q111
                                                     let q113 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q110
                                                     let q114 := RankCircuits.Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q68
                                                     have q115 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q112 q107 (@RankCircuits.Cash.Proof.aj ℝ q4 q113 q114)
                                                     have q116 := @RankCircuits.Cash.Proof.hmul _ q4 _ _ _ _ _ q106 q51 q115
                                                     have q117 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q90
                                                     have q118 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
                                                     have q119 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 s.q) q117 q118
                                                     have q120 := @RankCircuits.Cash.Proof.certify _ q4 RankCircuits.Cash.Proof.Kind.gt _ _ _ q119 (And.left small)
                                                     have q121 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨999999, 0, 0⟩) rfl
                                                     have q122 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨999999, 0, 0⟩) (⟨999999, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                                                     have q123 := @RankCircuits.Cash.Proof.hmul _ q4 _ _ _ _ _ q120 q121 q122
                                                     have q124 := @RankCircuits.Cash.Proof.aj ℝ q4 q114 (RankCircuits.Cash.Proof.leaf ⟨999999, 0, 0⟩ q8)
                                                     let q125 := RankCircuits.Cash.Proof.node q114 (RankCircuits.Cash.Proof.leaf { p := nat_lit 999999, n := nat_lit 0, d := nat_lit 0 } q8)
                                                     have q126 := @RankCircuits.Cash.Proof.left1 _ q4 _ _ _ _ _ q124 (@RankCircuits.Cash.Proof.aj ℝ q4 q113 q125)
                                                     have q127 := @RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q116 q123 q126
                                                     have q128 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                     have q129 := @RankCircuits.Cash.Proof.left0 _ q4 _ _ _ _ _ q128 (@RankCircuits.Cash.Proof.azl ℝ q4 q54)
                                                     have q130 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q45 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                     have q131 := @RankCircuits.Cash.Proof.both ℝ q4 q83 q55 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q110 q54 RankCircuits.Cash.Proof.z q54 q129 q130
                                                       (@RankCircuits.Cash.Proof.azr ℝ q4 q54)
                                                     have q132 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q68 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                     have q133 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q8 (⟨0, 1000000, 0⟩) (⟨999999, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q134 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q132 q133 (@RankCircuits.Cash.Proof.azl ℝ q4 q28)
                                                     have q135 := @RankCircuits.Cash.Proof.both ℝ q4 q85 q86 q113 q125 q54 q28 (RankCircuits.Cash.Proof.node q54 q28) q131 q134 (@RankCircuits.Cash.Proof.aj ℝ q4 q54 q28)
                                                     have q137 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q138 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q137 q26 q90
                                                     have q140 := fun (q1 : ¬1 / 2 < p none) => have q73 := (@RankCircuits.Cash.Proof.certify _ q4 RankCircuits.Cash.Proof.Kind.ge _ _ _ q72 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                                                       have q79 := (@RankCircuits.Cash.Proof.hmul _ q4 _ _ _ _ _ q73 q51 q78 :);
                                                       have q88 := (@RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q63 q79 q87 :);
                                                       have q136 := (@RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q88 q127 q135 :);
                                                       have q139 := (@RankCircuits.Cash.Proof.hadd _ q4 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q11 q136 q138 :); (@RankCircuits.Cash.Proof.hfalse _ q4 q139 :)
                                                     exact Classical.byContradiction q140)
  refine ⟨Spot.rect_good (by norm_num) hi (g.block.fx_cont ..) (L.sx_cont ..),
    Spot.rect_money (by norm_num) hi g.wx_pos g.spec.q_pos g.block.Rx_pos
      (fun _ hp => g.block.radius_x _ _ (g.x_dom hp)),
    fun _ hp => g.block.cover_x _ _ _ (g.x_dom hp),?_,
    fun h => (lt_irrefl (0:ℝ) h).elim,fun _ => rig⟩
  intro p hp
  change _ ≤ 2*s.q
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q3 := And.left (And.right (And.right (And.right small)))
   have q9 := fun (q1 : ¬|p none - 1| ≤ 2 * s.q) => have q4 : (s.h : ℝ) ≤ s.q := (q3 :); have q5 : (0 : ℝ) < s.q := ((And.left small) :); have q6 : ((2 * s.q) : ℝ) < (|p none - 1|) := ((not_le.mp q1) :);
     have q7 : ((|p none - 1|) : ℝ) ≤ (s.h / 2) := ((rig _ hp) :); (lt_irrefl _ (by linear_combination q4 + 3 * q5 + 2 * q6 + 2 * q7 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q9)

set_option maxHeartbeats 4000000 in
lemma gy (r i) : Facet.GoodY G s.tint B.χ L.β (L.y a r i) := by
  have small := g.spec.cashbox
  have sh p (hp : p ∈ L.Y a) := g.block.vert_y p (g.y_dom hp)
  have hi p (hp : p ∈ L.Y a) : s.δ/2 < p none := by (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                     have q4 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                                     have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q4 rfl
                                                     have q6 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 2) q5
                                                     let q7 := RankCircuits.Cash.Proof.pre s.δ 1 RankCircuits.Cash.Proof.eps
                                                     have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q7) rfl
                                                     have q9 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 s.δ) q6 q8
                                                     have q10 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 s.δ 2) q9
                                                     let q11 := RankCircuits.Cash.Proof.pre (p none) 1 RankCircuits.Cash.Proof.eps
                                                     have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q13 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (p none)) q12
                                                     let q14 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                                     have q15 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q7) q14
                                                     have q16 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q10 q13 q15
                                                     let q19 := p none - s.δ
                                                     have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q21 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 s.δ) q20
                                                     let q22 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                                     let q23 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                                     have q24 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (p none)) q21 (@RankCircuits.Cash.Proof.ajs ℝ q3 q22 q23)
                                                     let q25 := RankCircuits.Cash.Proof.pre |q19| 1 RankCircuits.Cash.Proof.eps
                                                     have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q27 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (|q19|)) q26
                                                     let q28 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q25
                                                     let q29 := RankCircuits.Cash.Proof.node q28 q23
                                                     have q30 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q23 q28) (@RankCircuits.Cash.Proof.aj ℝ q3 q29 q22)
                                                     have q31 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q24 q27 q30
                                                     have q33 := fun (q18 : |q19| = q19) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q31 q18
                                                     have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q36 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                                     have q37 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q35 q12 q36
                                                     let q38 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                     have q39 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q28 q38) q14
                                                     have q40 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q38 q28) q39
                                                     have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q24 q37) q27 q40
                                                     have q43 := fun (q34 : |q19| = -q19) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q41 q34
                                                     have q44 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q3 q19)
                                                     have q46 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q47 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q20 q46 q36
                                                     have q48 := RankCircuits.Cash.Proof.normNeg _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q24 q37) q47
                                                     let q49 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q25
                                                     have q50 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q49 q23) q22
                                                     have q51 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q49 q23) q50
                                                     have q52 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (|q19|)) q48 q51
                                                     have q53 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q52 (And.left (And.right q44))
                                                     have q54 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q36
                                                     have q55 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 s.δ) q54 (@RankCircuits.Cash.Proof.azr ℝ q3 q38)
                                                     have q56 := And.right (And.right (And.right (And.right small)))
                                                     have q57 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q55 (And.left q56)
                                                     have q58 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q53 q57 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q22 q38 q49 _ (@RankCircuits.Cash.Proof.left1 ℝ _ q49 q23 q38 _ q49 q35
                                                       (@RankCircuits.Cash.Proof.azr ℝ _ q49)) (@RankCircuits.Cash.Proof.aj ℝ _ q49 q22))
                                                     have q59 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl
                                                     have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q7) rfl
                                                     have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q11) rfl
                                                     have q62 := @RankCircuits.Cash.Proof.aj ℝ q3 q38 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q11)
                                                     have q63 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q60 q61 q62
                                                     have q65 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q11 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q66 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q49 q38) q14
                                                     have q67 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q49 q38) q65 q66
                                                     have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 500000, 0⟩) (⟨500000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q11) rfl
                                                     have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 500000, 0⟩) (⟨500000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q25) (@Eq.refl Bool true)
                                                     have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 500000, 0⟩) (⟨0, 500000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q7) rfl
                                                     let q75 := RankCircuits.Cash.Proof.leaf ⟨500000, 0, 0⟩ q25
                                                     let q76 := RankCircuits.Cash.Proof.leaf ⟨0, 500000, 0⟩ q7
                                                     have q77 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q73 q74 (@RankCircuits.Cash.Proof.aj ℝ q3 q75 q76)
                                                     have q78 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q75 q76) (RankCircuits.Cash.Proof.leaf ⟨500000, 0, 0⟩ q11)
                                                     have q79 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q77 q72 q78
                                                     have q80 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                     have q81 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                                                     have q82 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 10)
                                                     have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q4 rfl
                                                     have q84 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q82 q83
                                                     have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q4 rfl
                                                     have q86 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q84 (@RankCircuits.Cash.Proof.normNat ℝ q3 10) q85
                                                     have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q4 rfl
                                                     have q88 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q86 q87
                                                     have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q4 rfl
                                                     have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q4 rfl
                                                     have q91 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) (RankCircuits.Cash.Proof.invConst _ _ _ q88 q89) q90
                                                     let q92 := RankCircuits.Cash.Proof.pre s.q 1 RankCircuits.Cash.Proof.eps
                                                     have q93 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q94 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 s.q) q93
                                                     have q95 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q92)
                                                     have q96 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q81 q91) q94 q95
                                                     have q97 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q96 (And.left (And.right small))
                                                     have q98 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1000000, 0, 0⟩) rfl
                                                     have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q4 rfl
                                                     have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q92) rfl
                                                     have q101 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q92)
                                                     have q102 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q99 q100 q101
                                                     have q103 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q97 q98 q102
                                                     have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q7) rfl
                                                     have q105 := RankCircuits.Cash.Proof.preL s.δ _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q3 q92)
                                                     have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) q105 rfl
                                                     have q107 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q104 q106 (@RankCircuits.Cash.Proof.aj ℝ _ q38 _)
                                                     have q108 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q57 q103 q107
                                                     have q109 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl
                                                     let q110 := RankCircuits.Cash.Proof.pre s.δ 1 q92
                                                     have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 1⟩) (⟨0, 500000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q110) rfl
                                                     have q112 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q8 q111 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                     have q113 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q108 q109 q112
                                                     have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q11) rfl
                                                     have q115 := RankCircuits.Cash.Proof.preL (p none) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q3 q92)
                                                     have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) q115 rfl
                                                     have q117 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q114 q116 (@RankCircuits.Cash.Proof.ajs ℝ _ q14 _)
                                                     let q118 := RankCircuits.Cash.Proof.pre (p none) 1 q92
                                                     let q119 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q118
                                                     let q120 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q110
                                                     have q121 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q38 q119) (RankCircuits.Cash.Proof.node q120 q14)
                                                     have q122 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q38 q119) (@RankCircuits.Cash.Proof.aj ℝ q3 q120 q14) q121
                                                     have q123 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q107 q117 q122
                                                     have q124 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q57 q109 q8
                                                     have q125 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q7 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                                                     have q126 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q125 (@RankCircuits.Cash.Proof.aj ℝ q3 q38 q14)
                                                     have q129 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨499999, 0, 0⟩) rfl
                                                     have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨499999, 0, 0⟩) (⟨499999, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q7) rfl
                                                     have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨499999, 0, 0⟩) (⟨499999000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q118) rfl
                                                     have q132 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q130 q131 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                     have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨499999, 0, 0⟩) (⟨0, 499999000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q110) rfl
                                                     have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨499999, 0, 0⟩) (⟨0, 499999, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q11) rfl
                                                     have q135 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q133 q134 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                     let q136 := RankCircuits.Cash.Proof.leaf ⟨499999000000, 0, 0⟩ q118
                                                     let q137 := RankCircuits.Cash.Proof.leaf ⟨0, 499999, 0⟩ q11
                                                     have q138 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨499999, 0, 0⟩ q7) q136) (RankCircuits.Cash.Proof.node
                                                       (RankCircuits.Cash.Proof.leaf ⟨0, 499999000000, 0⟩ q110) q137)
                                                     have q139 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q132 q135 q138
                                                     have q141 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q7 (⟨1, 0, 1⟩) (⟨499999, 0, 0⟩) (⟨999999, 0, 1⟩) rfl
                                                     let q142 := RankCircuits.Cash.Proof.leaf ⟨999999, 0, 1⟩ q7
                                                     let q143 := RankCircuits.Cash.Proof.node q142 q136
                                                     have q144 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨499999, 0, 0⟩ q7) q136 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q7) q142 q143 q141
                                                       (@RankCircuits.Cash.Proof.aj ℝ q3 q142 q136)
                                                     have q145 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q110 (⟨0, 500000, 0⟩) (⟨0, 499999000000, 0⟩) (⟨0, 499999500000, 0⟩) rfl
                                                     let q146 := RankCircuits.Cash.Proof.leaf ⟨0, 499999500000, 0⟩ q110
                                                     have q147 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q145 (@RankCircuits.Cash.Proof.aj ℝ q3 q146 q137)
                                                     have q148 := @RankCircuits.Cash.Proof.aj ℝ q3 q143 (RankCircuits.Cash.Proof.node q146 q137)
                                                     have q149 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q144 q147 q148
                                                     have q151 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q7 (⟨0, 500000, 0⟩) (⟨999999, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                     let q152 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q7
                                                     let q153 := RankCircuits.Cash.Proof.node q152 q136
                                                     have q154 := @RankCircuits.Cash.Proof.right0 ℝ _ q142 q136 q76 q152 q153 q151 (@RankCircuits.Cash.Proof.aj ℝ q3 q152 q136)
                                                     have q155 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q154 (@RankCircuits.Cash.Proof.aj ℝ q3 q75 q153)
                                                     have q156 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q11 (⟨500000, 0, 0⟩) (⟨0, 499999, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     let q157 := RankCircuits.Cash.Proof.node q146 q22
                                                     have q158 := @RankCircuits.Cash.Proof.right1 ℝ _ q146 q137 (RankCircuits.Cash.Proof.leaf ⟨500000, 0, 0⟩ q11) q22 q157 q156 (@RankCircuits.Cash.Proof.aj ℝ q3 q146 q22)
                                                     have q159 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q75 q153) q157
                                                     have q160 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q155 q158 q159
                                                     have q162 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q92)
                                                     have q163 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 s.q) q54 q162
                                                     have q164 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q163 (And.left small)
                                                     have q165 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 rfl
                                                     have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q115 rfl
                                                     have q167 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q165 q166 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                     have q169 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨499999000000, 0, 0⟩) rfl
                                                     have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨499999000000, 0, 0⟩) (⟨0, 499999000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q118) rfl
                                                     have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨499999000000, 0, 0⟩) (⟨499999000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q110) rfl
                                                     have q172 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q170 q171 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                     have q174 := RankCircuits.Cash.Proof.preR s.δ _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q92)
                                                     have q175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q174 rfl
                                                     have q176 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 s.q) (@RankCircuits.Cash.Proof.normAtom ℝ q3 s.δ) q175
                                                     have q177 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q110) q28
                                                     have q178 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q176 q27 q177
                                                     have q179 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q178 (sh _ hp)
                                                     have q180 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨500000, 0, 0⟩) rfl
                                                     have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨500000, 0, 0⟩) (⟨0, 500000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q25) rfl
                                                     have q182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨500000, 0, 0⟩) (⟨500000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q110) rfl
                                                     let q183 := RankCircuits.Cash.Proof.leaf ⟨0, 500000, 0⟩ q25
                                                     have q184 := @RankCircuits.Cash.Proof.aj ℝ q3 q183 (RankCircuits.Cash.Proof.leaf ⟨500000, 0, 0⟩ q110)
                                                     have q185 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q181 q182 q184
                                                     have q186 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q179 q180 q185
                                                     have q187 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q110 (⟨499999000000, 0, 0⟩) (⟨500000, 0, 0⟩) (⟨499999500000, 0, 0⟩) rfl
                                                     let q188 := RankCircuits.Cash.Proof.leaf ⟨0, 499999000000, 0⟩ q118
                                                     have q189 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q183 q188) (RankCircuits.Cash.Proof.leaf ⟨499999500000, 0, 0⟩ q110)
                                                     have q190 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q188 q183) q187 q189
                                                     have q192 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q25 (⟨500000, 0, 0⟩) (⟨0, 500000, 0⟩) rfl
                                                     have q193 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q118 (⟨499999000000, 0, 0⟩) (⟨0, 499999000000, 0⟩) rfl
                                                     have q194 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q193 (@RankCircuits.Cash.Proof.azr ℝ q3 q152)
                                                     have q195 := @RankCircuits.Cash.Proof.both ℝ _ q75 q153 q183 q188 RankCircuits.Cash.Proof.z q152 q152 q192 q194 (@RankCircuits.Cash.Proof.azl ℝ q3 q152)
                                                     have q196 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q110 (⟨0, 499999500000, 0⟩) (⟨499999500000, 0, 0⟩) rfl
                                                     have q197 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q196 (@RankCircuits.Cash.Proof.azl ℝ q3 q22)
                                                     have q198 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q195 q197 (@RankCircuits.Cash.Proof.aj ℝ q3 q152 q22)
                                                     have q200 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                     have q201 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q200 q46 q36
                                                     have q203 := fun (q1 : ¬s.δ / 2 < p none) => have q17 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q16 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                                                       have q64 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q17 q59 q63 :);
                                                       have q68 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q58 q64 q67 :); have q70 := (fun
                                                       (q45 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q29 q22)) =>
                                                       have q69 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q45 q68 (@RankCircuits.Cash.Proof.both ℝ _ q29 q22 _ q14 _ _ _
                                                       (@RankCircuits.Cash.Proof.both ℝ _ q28 q23 q49 q38 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q25 _ _ rfl) q35 q36) q12 q36) :); (RankCircuits.Cash.Proof.hfalse q69 :) :);
                                                       have q71 := (Or.resolve_left (Or.imp q33 q43 (And.right (And.right q44))) q70 :); have q127 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q124 q17 q126 :);
                                                       have q128 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q127 q103 q123 :);
                                                       have q140 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q128 q129 q139 :);
                                                       have q150 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q113 q140 q149 :);
                                                       have q161 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q71 q79) q150 q160 :);
                                                       have q168 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q127 q164 q167 :);
                                                       have q173 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q168 q169 q172 :);
                                                       have q191 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q173 q186 q190 :);
                                                       have q199 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q161 q191 q198 :);
                                                       have q202 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q17 q199 q201 :); (RankCircuits.Cash.Proof.hfalse q202 :)
                                                     exact Classical.byContradiction q203)
  refine ⟨Spot.rect_good (by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                              have q4 := And.right (And.right (And.right (And.right small)))
                              have q7 := fun (q1 : ¬0 < s.δ / 2) => have q3 : ((s.δ / 2) : ℝ) ≤ 0 := ((not_lt.mp q1) :); have q5 : (0 : ℝ) < s.δ := ((And.left q4) :); (lt_irrefl _ (by linear_combination q3 + (1 / 2) * q5 : (0 : ℝ) < 0) :)
                              exact Classical.byContradiction q7)) hi (g.block.fy_cont ..) (L.sy_cont ..),
    Spot.rect_money (by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         have q4 := And.right (And.right (And.right (And.right small)))
                         have q7 := fun (q1 : ¬0 < s.δ / 2) => have q3 : ((s.δ / 2) : ℝ) ≤ 0 := ((not_lt.mp q1) :); have q5 : (0 : ℝ) < s.δ := ((And.left q4) :); (lt_irrefl _ (by linear_combination q3 + (1 / 2) * q5 : (0 : ℝ) < 0) :)
                         exact Classical.byContradiction q7)) hi g.wy_pos g.spec.q_pos g.block.Ry_pos
      (fun _ hp => g.block.radius_y _ (g.y_dom hp)),
    fun _ hp => g.block.cover_y _ _ _ (g.y_dom hp),sh,?_⟩
  intro p hp
  exact (g.block.χ_y p (g.y_dom hp)).trans (show _ ≤ s.h/2 by (set_option backward.isDefEq.respectTransparency false in
                                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                                               have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                               have q7 := fun (q1 : ¬s.h / 8 ≤ s.h / 2) => have q4 : (0 : ℝ) < s.h := ((And.left (And.right (And.right small))) :); have q5 : ((s.h / 2) : ℝ) < (s.h / 8) := ((not_le.mp q1) :);
                                                                 (lt_irrefl _ (by linear_combination q4 + (8 / 3) * q5 : (0 : ℝ) < 0) :)
                                                               exact Classical.byContradiction q7))

set_option maxHeartbeats 4000000 in
lemma gz (r j) : Facet.GoodZ G s.tint (L.z a r j) := by
  have small := g.spec.cashbox
  have rig p (hp : p ∈ L.Z a j) := g.z_dom hp none
  simp [g.block.C_none,g.block.D_none,Block.wz,g.spec.axes_none,g.block.w_none] at rig
  have hi p (hp : p ∈ L.Z a j) : 1/2 < p none := by (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     have q3 := And.left (And.right (And.right (And.right small)))
                                                     let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                     let q5 := RankCircuits.Cash.Proof.pre s.h (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                     have q6 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q7 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 s.h) q6
                                                     let q8 := RankCircuits.Cash.Proof.pre s.q (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                     have q9 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                                     have q10 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 s.q) q7 q9
                                                     have q11 := @RankCircuits.Cash.Proof.certify _ q4 RankCircuits.Cash.Proof.Kind.ge _ _ _ q10 q3
                                                     have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                     have q13 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                                                     have q14 := @RankCircuits.Cash.Proof.normPowOne _ q4 _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 10)
                                                     have q15 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                                     have q16 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q15 rfl
                                                     have q17 := @RankCircuits.Cash.Proof.powDouble _ q4 _ _ _ _ q14 q16
                                                     have q18 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q15 rfl
                                                     have q19 := @RankCircuits.Cash.Proof.powSucc _ q4 _ _ _ _ _ q17 (@RankCircuits.Cash.Proof.normNat ℝ q4 10) q18
                                                     have q20 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q15 rfl
                                                     have q21 := @RankCircuits.Cash.Proof.powDouble _ q4 _ _ _ _ q19 q20
                                                     have q22 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q15 rfl
                                                     have q23 := @RankCircuits.Cash.Proof.invConst _ q4 _ _ _ q21 q22
                                                     have q24 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q15 rfl
                                                     have q25 := @RankCircuits.Cash.Proof.normMul _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q23 q24
                                                     have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q27 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 s.q) q26
                                                     let q28 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q8
                                                     have q29 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) q28
                                                     have q30 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ (Eq.trans q13 q25) q27 q29
                                                     have q31 := @RankCircuits.Cash.Proof.certify _ q4 RankCircuits.Cash.Proof.Kind.ge _ _ _ q30 (And.left (And.right small))
                                                     have q32 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000000, 0, 0⟩) rfl
                                                     have q33 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                                                     have q34 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                                                     let q35 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1000000, d := nat_lit 0 } q8
                                                     have q36 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q35
                                                     have q37 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q33 q34 q36
                                                     have q38 := @RankCircuits.Cash.Proof.hmul _ q4 _ _ _ _ _ q31 q32 q37
                                                     have q39 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q15 rfl
                                                     have q40 := @RankCircuits.Cash.Proof.invConst _ q4 _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q39
                                                     have q41 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q5) rfl
                                                     have q42 := @RankCircuits.Cash.Proof.normMul _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 s.h) q40 q41
                                                     have q43 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 s.h 2) q42
                                                     let q44 := p none - (1 + s.δ)
                                                     let q45 := RankCircuits.Cash.Proof.pre |q44| (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                     have q46 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q47 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (|q44|)) q46
                                                     have q48 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q5) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q45)
                                                     have q49 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ q43 q47 q48
                                                     have q50 := @RankCircuits.Cash.Proof.certify _ q4 RankCircuits.Cash.Proof.Kind.ge _ _ _ q49 (rig _ hp)
                                                     have q51 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
                                                     have q52 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q5) rfl
                                                     have q53 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q45) (@Eq.refl Bool true)
                                                     let q54 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q5
                                                     let q55 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q45
                                                     have q56 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q52 q53 (@RankCircuits.Cash.Proof.aj ℝ q4 q54 q55)
                                                     have q57 := @RankCircuits.Cash.Proof.hmul _ q4 _ _ _ _ _ q50 q51 q56
                                                     have q58 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q54
                                                     let q59 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q54
                                                     have q60 := @RankCircuits.Cash.Proof.right0 _ q4 _ _ _ _ _ q58 (@RankCircuits.Cash.Proof.aj ℝ q4 q59 q55)
                                                     have q61 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q59 q55) q35
                                                     have q62 := @RankCircuits.Cash.Proof.left0 _ q4 _ _ _ _ _ q60 q61
                                                     have q63 := @RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q38 q57 q62
                                                     have q64 := @RankCircuits.Cash.Proof.invConst _ q4 _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 2) q39
                                                     have q65 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q15 rfl
                                                     have q66 := @RankCircuits.Cash.Proof.normMul _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q64 q65
                                                     have q67 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 1 2) q66
                                                     let q68 := RankCircuits.Cash.Proof.pre (p none) (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                     have q69 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q70 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (p none)) q69
                                                     have q71 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q68)
                                                     have q72 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ q67 q70 q71
                                                     have q74 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                                                     have q75 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q68) rfl
                                                     let q76 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q68
                                                     have q77 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q76
                                                     have q78 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q74 q75 q77
                                                     have q80 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                     have q81 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q54
                                                     have q82 := @RankCircuits.Cash.Proof.left0 _ q4 _ _ _ _ _ q80 q81
                                                     let q83 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q54
                                                     have q84 := @RankCircuits.Cash.Proof.left0 _ q4 _ _ _ _ _ q82 (@RankCircuits.Cash.Proof.aj ℝ q4 q83 q55)
                                                     let q85 := RankCircuits.Cash.Proof.node q83 q55
                                                     let q86 := RankCircuits.Cash.Proof.node q76 q35
                                                     have q87 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q84 (@RankCircuits.Cash.Proof.ajs ℝ q4 q35 q76) (@RankCircuits.Cash.Proof.aj ℝ q4 q85 q86)
                                                     have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     let q90 := RankCircuits.Cash.Proof.pre s.δ (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                     have q91 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q92 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                                     have q93 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q89 q91 q92
                                                     have q94 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q90)
                                                     have q95 := @RankCircuits.Cash.Proof.normAdd _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) (@RankCircuits.Cash.Proof.normAtom ℝ q4 s.δ) q94
                                                     have q96 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ q95 q93
                                                     have q97 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q68) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q90)
                                                     let q98 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q68)
                                                       (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q90)
                                                     have q99 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q98
                                                     have q100 := @RankCircuits.Cash.Proof.right1 _ q4 _ _ _ _ _ q97 q99
                                                     have q101 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (p none)) q96 q100
                                                     have q102 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q103 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q104 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q69 q103 q92
                                                     have q105 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q102 q104 q92
                                                     have q106 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ q101 q105
                                                     have q107 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q108 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q107 q91 q92
                                                     have q109 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q89 q108 q92
                                                     have q110 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ q106 q109
                                                     let q111 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q45
                                                     have q112 := @RankCircuits.Cash.Proof.ajs ℝ q4 q111 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                     have q113 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q111) q98
                                                     have q114 := @RankCircuits.Cash.Proof.right0 _ q4 _ _ _ _ _ q112 q113
                                                     have q115 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 (|q44|)) q110 q114
                                                     have q116 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q4 q44)
                                                     have q117 := @RankCircuits.Cash.Proof.certify _ q4 RankCircuits.Cash.Proof.Kind.ge _ _ _ q115 (And.left (And.right q116))
                                                     have q118 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q15 rfl
                                                     have q119 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q45) rfl
                                                     let q120 := RankCircuits.Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q45
                                                     have q121 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q120
                                                     have q122 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q118 q119 q121
                                                     have q123 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q68) rfl
                                                     have q124 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q90) rfl
                                                     let q125 := RankCircuits.Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q68
                                                     have q126 := @RankCircuits.Cash.Proof.aj ℝ q4 q125 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q90)
                                                     have q127 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q123 q124 q126
                                                     let q128 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q120
                                                     have q129 := @RankCircuits.Cash.Proof.aj ℝ q4 q128 (RankCircuits.Cash.Proof.node q125 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q90))
                                                     have q130 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q122 q127 q129
                                                     have q131 := @RankCircuits.Cash.Proof.hmul _ q4 _ _ _ _ _ q117 q51 q130
                                                     have q132 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q92
                                                     have q133 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
                                                     have q134 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 s.q) q132 q133
                                                     have q135 := @RankCircuits.Cash.Proof.certify _ q4 RankCircuits.Cash.Proof.Kind.gt _ _ _ q134 (And.left small)
                                                     have q136 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨999999, 0, 0⟩) rfl
                                                     have q137 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨999999, 0, 0⟩) (⟨999999, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q8) rfl
                                                     have q138 := @RankCircuits.Cash.Proof.hmul _ q4 _ _ _ _ _ q135 q136 q137
                                                     have q139 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q90)
                                                     have q140 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 s.δ) q132 q139
                                                     have q141 := And.right (And.right (And.right (And.right small)))
                                                     have q142 := @RankCircuits.Cash.Proof.certify _ q4 RankCircuits.Cash.Proof.Kind.gt _ _ _ q140 (And.left q141)
                                                     have q143 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q90) rfl
                                                     have q144 := @RankCircuits.Cash.Proof.hmul _ q4 _ _ _ _ _ q142 q51 q143
                                                     let q145 := RankCircuits.Cash.Proof.leaf { p := nat_lit 999999, n := nat_lit 0, d := nat_lit 0 } q8
                                                     have q146 := @RankCircuits.Cash.Proof.aj ℝ q4 q145 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q90)
                                                     have q147 := @RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q138 q144 q146
                                                     have q148 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q90 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                     have q149 := @RankCircuits.Cash.Proof.right1 _ q4 _ _ _ _ _ q148 (@RankCircuits.Cash.Proof.azr ℝ q4 q145)
                                                     have q150 := @RankCircuits.Cash.Proof.left1 _ q4 _ _ _ _ _ q149 (@RankCircuits.Cash.Proof.aj ℝ q4 q125 q145)
                                                     let q151 := RankCircuits.Cash.Proof.node q125 q145
                                                     have q152 := @RankCircuits.Cash.Proof.left1 _ q4 _ _ _ _ _ q150 (@RankCircuits.Cash.Proof.aj ℝ q4 q128 q151)
                                                     have q153 := @RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q131 q147 q152
                                                     have q154 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                     have q155 := @RankCircuits.Cash.Proof.left0 _ q4 _ _ _ _ _ q154 (@RankCircuits.Cash.Proof.azl ℝ q4 q54)
                                                     have q156 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q45 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                     have q157 := @RankCircuits.Cash.Proof.both ℝ q4 q83 q55 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q120 q54 RankCircuits.Cash.Proof.z q54 q155 q156
                                                       (@RankCircuits.Cash.Proof.azr ℝ q4 q54)
                                                     have q158 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q68 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                     have q159 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q8 (⟨0, 1000000, 0⟩) (⟨999999, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q160 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q158 q159 (@RankCircuits.Cash.Proof.azl ℝ q4 q28)
                                                     have q161 := @RankCircuits.Cash.Proof.both ℝ q4 q85 q86 q128 q151 q54 q28 (RankCircuits.Cash.Proof.node q54 q28) q157 q160 (@RankCircuits.Cash.Proof.aj ℝ q4 q54 q28)
                                                     have q163 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q164 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q163 q26 q92
                                                     have q166 := fun (q1 : ¬1 / 2 < p none) => have q73 := (@RankCircuits.Cash.Proof.certify _ q4 RankCircuits.Cash.Proof.Kind.ge _ _ _ q72 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                                                       have q79 := (@RankCircuits.Cash.Proof.hmul _ q4 _ _ _ _ _ q73 q51 q78 :);
                                                       have q88 := (@RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q63 q79 q87 :);
                                                       have q162 := (@RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q88 q153 q161 :);
                                                       have q165 := (@RankCircuits.Cash.Proof.hadd _ q4 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q11 q162 q164 :); (@RankCircuits.Cash.Proof.hfalse _ q4 q165 :)
                                                     exact Classical.byContradiction q166)
  refine ⟨Spot.rect_good (by norm_num) hi (g.block.fz_cont ..) (L.sz_cont ..),
    ?_,?_,fun _ => rig⟩
  · intro _ hp
    refine interior_mono ?_ (g.z_interior hp)
    exact fun p => g.block.cover_z _ _ _
  · intro p hp
    change _ ≤ 2*s.q
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := p none - 1
     let q3 := |q2|
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q6 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
     have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q6 rfl
     have q8 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) q7
     let q9 := RankCircuits.Cash.Proof.pre s.h 1 RankCircuits.Cash.Proof.eps
     have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q9) rfl
     have q11 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.h) q8 q10
     have q12 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 s.h 2) q11
     let q13 := p none - (1 + s.δ)
     let q14 := RankCircuits.Cash.Proof.pre |q13| 1 RankCircuits.Cash.Proof.eps
     have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q16 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (|q13|)) q15
     let q17 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14
     have q18 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q9) q17
     have q19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q12 q16 q18
     have q20 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q19 (rig _ hp)
     have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q23 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q22
     let q24 := RankCircuits.Cash.Proof.pre (p none) 1 RankCircuits.Cash.Proof.eps
     let q25 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24
     have q26 := @RankCircuits.Cash.Proof.ajs ℝ q5 q25 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have q27 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (p none)) q23 q26
     let q28 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
     have q29 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q30 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q29
     let q31 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q28
     have q32 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q31
     have q33 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q31) q25
     have q34 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q27 q30 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q32 q33)
     have q36 := fun (q21 : |q2| = q2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q34 q21
     have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q40 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
     have q41 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q38 q39 q40
     have q42 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q31
     let q43 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q31
     let q44 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q24
     have q45 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q42 (@RankCircuits.Cash.Proof.aj ℝ q5 q43 q44)
     have q46 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q27 q41) q30 q45
     have q48 := fun (q37 : |q2| = -q2) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q46 q37
     have q49 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q5 q2)
     let q51 := RankCircuits.Cash.Proof.pre s.δ 1 RankCircuits.Cash.Proof.eps
     have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q53 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q22 q52 q40
     have q54 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q53
     have q55 := @RankCircuits.Cash.Proof.aj ℝ q5 q25 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q51)
     have q56 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q25 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q51))
     have q57 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (p none)) q54 (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q55 q56)
     have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q59 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q39 q58 q40
     have q60 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q38 q59 q40
     have q61 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q62 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q61 q52 q40
     have q63 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q22 q62 q40
     have q64 := RankCircuits.Cash.Proof.normNeg _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q57 q60) q63
     have q65 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (|q13|)) q64 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q66 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q5 q13)
     have q67 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q65 (And.left (And.right q66))
     let q68 := RankCircuits.Cash.Proof.pre s.q 1 RankCircuits.Cash.Proof.eps
     have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q68) rfl
     have q70 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.q) q69
     have q71 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q68 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q72 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q70 q71) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q75 := And.left (And.right (And.right (And.right small)))
     have q76 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q77 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.h) q76
     have q78 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q68) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
     have q79 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.q) q77 q78
     have q80 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q79 q75
     have q81 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl
     have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q68) rfl
     have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q9) rfl
     let q84 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q9
     have q85 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q68) q84
     have q86 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q82 q83 q85
     have q87 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q80 q81 q86
     have q88 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q40
     have q89 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q68)
     have q90 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.q) q88 q89
     have q91 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q90 (And.left small)
     have q92 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨3, 0, 1⟩) rfl
     have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) (⟨3, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q68) rfl
     have q94 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q91 q92 q93
     let q95 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q51
     have q96 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.δ) q88 (@RankCircuits.Cash.Proof.azr ℝ q5 q95)
     have q97 := And.right (And.right (And.right (And.right small)))
     have q98 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q96 (And.left q97)
     have q99 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q20 q98 (@RankCircuits.Cash.Proof.left1 ℝ _ q17 _ q95 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q95) (@RankCircuits.Cash.Proof.aj ℝ _ q17 _))
     have q100 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q94 q99 (@RankCircuits.Cash.Proof.right1 ℝ _ q17 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       (@RankCircuits.Cash.Proof.aj ℝ _ q17 _))
     have q101 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q68 (⟨1, 0, 1⟩) (⟨3, 0, 1⟩) (⟨2, 0, 0⟩) rfl
     have q102 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q103 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q102 (@RankCircuits.Cash.Proof.azl ℝ q5 q95)
     let q104 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q68
     have q105 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q101 q103 (@RankCircuits.Cash.Proof.aj ℝ q5 q104 q95)
     have q106 := @RankCircuits.Cash.Proof.aj ℝ q5 q17 (RankCircuits.Cash.Proof.node q104 q95)
     have q107 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q105 q106
     have q108 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q87 q100 q107
     have q109 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     let q110 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q28
     have q111 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q110
     have q112 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q15 q109) q111
     have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q68 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q114 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q113 q58 q40
     have q115 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q114 (@RankCircuits.Cash.Proof.azr ℝ q5 q25)
     have q116 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q110) q25
     have q117 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q112 q115 q116
     have q122 := RankCircuits.Cash.Proof.preL s.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q9)
     have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q122 rfl
     have q124 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.q) (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.h) q123
     have q125 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.δ) q52
     have q126 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q124 q125 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q127 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q126 (And.left (And.right q97))
     have q128 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1500000, 0, 0⟩) rfl
     let q129 := RankCircuits.Cash.Proof.pre s.q 1 q9
     have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1500000, 0, 0⟩) (⟨1500000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q129) rfl
     have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1500000, 0, 0⟩) (⟨0, 1500000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q51) rfl
     have q132 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q130 q131 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q133 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q127 q128 q132
     have q135 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q136 := RankCircuits.Cash.Proof.leaf ⟨1500000, 0, 0⟩ q129
     have q137 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q135 (@RankCircuits.Cash.Proof.azl ℝ q5 q136)
     have q138 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q136
     have q139 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q137 q138
     let q140 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q68) (RankCircuits.Cash.Proof.leaf ⟨0, 1500000, 0⟩ q51)
     let q141 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q136
     let q142 := RankCircuits.Cash.Proof.node q25 q140
     have q143 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q139 (@RankCircuits.Cash.Proof.aj ℝ q5 q25 q140) (@RankCircuits.Cash.Proof.aj ℝ q5 q141 q142)
     have q145 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1499999, 0, 0⟩) rfl
     have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1499999, 0, 0⟩) (⟨1499999, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q51) rfl
     have q147 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q98 q145 q146
     have q148 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q149 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
     have q150 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 10)
     have q151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q6 rfl
     have q152 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q150 q151
     have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q6 rfl
     have q154 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q152 (@RankCircuits.Cash.Proof.normNat ℝ q5 10) q153
     have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q6 rfl
     have q156 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q154 q155
     have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q6 rfl
     have q158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q6 rfl
     have q159 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (RankCircuits.Cash.Proof.invConst _ _ _ q156 q157) q158
     have q160 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q161 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.q) q160
     have q162 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q68)
     have q163 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q149 q159) q161 q162
     have q164 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q163 (And.left (And.right small))
     have q165 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1000000, 0, 0⟩) rfl
     have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
     have q167 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q68) rfl
     have q168 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q68)
     have q169 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q166 q167 q168
     have q170 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q164 q165 q169
     have q171 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
     have q172 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 s.h) q88 q171
     have q173 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q172 (And.left (And.right (And.right small)))
     have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q9) rfl
     have q175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) q122 rfl
     have q176 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q174 q175 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q177 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q170 q173 q176
     have q178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨3, 0, 1⟩) (⟨0, 1500000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q129) rfl
     have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) (⟨3, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q9) rfl
     have q180 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q178 q179 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q181 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q177 q92 q180
     have q182 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q13 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (|q13|)) (RankCircuits.Cash.Proof.normNeg _ _ _ q57 q60)
       (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))) (And.left q66)
     have q183 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q181 q182 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.right1 ℝ _ q44 q95 _ _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ _ q95) (@RankCircuits.Cash.Proof.aj ℝ _ q44 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q184 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q9 (⟨0, 2, 0⟩) (⟨3, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q185 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q184 (@RankCircuits.Cash.Proof.aj ℝ q5 q84 q95)
     let q186 := RankCircuits.Cash.Proof.node q84 q95
     have q187 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q185 (@RankCircuits.Cash.Proof.aj ℝ q5 q104 q186)
     let q188 := RankCircuits.Cash.Proof.node q104 q186
     have q189 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q187 (@RankCircuits.Cash.Proof.aj ℝ q5 q44 q188)
     let q190 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14
     let q191 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q190
     let q192 := RankCircuits.Cash.Proof.leaf ⟨0, 1500000, 0⟩ q129
     let q193 := RankCircuits.Cash.Proof.node q191 q192
     have q194 := @RankCircuits.Cash.Proof.aj ℝ q5 q193 (RankCircuits.Cash.Proof.node q44 q188)
     have q195 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q189 q194
     have q196 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl
     have q197 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q68) rfl
     have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q9) rfl
     have q199 := @RankCircuits.Cash.Proof.aj ℝ q5 q104 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q9)
     have q200 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q197 q198 q199
     have q201 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q80 q196 q200
     have q202 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q201 q183 q195
     have q203 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q51 (⟨1499999, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1500000, 0, 0⟩) rfl
     have q204 := @RankCircuits.Cash.Proof.aj ℝ q5 q84 (RankCircuits.Cash.Proof.leaf ⟨1500000, 0, 0⟩ q51)
     have q205 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q203 q204
     let q206 := RankCircuits.Cash.Proof.node q84 (RankCircuits.Cash.Proof.leaf ⟨1500000, 0, 0⟩ q51)
     have q207 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q205 (@RankCircuits.Cash.Proof.aj ℝ q5 q104 q206)
     let q208 := RankCircuits.Cash.Proof.node q104 q206
     have q209 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q207 (@RankCircuits.Cash.Proof.aj ℝ q5 q44 q208)
     let q210 := RankCircuits.Cash.Proof.node q44 q208
     have q211 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q209 (@RankCircuits.Cash.Proof.aj ℝ q5 q193 q210)
     have q212 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q147 q202 q211
     have q213 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q190 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q190 q38
       (@RankCircuits.Cash.Proof.azl ℝ q5 q190)
     have q214 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q129 (⟨1500000, 0, 0⟩) (⟨0, 1500000, 0⟩) rfl
     have q215 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q136 q191 q192 q190 RankCircuits.Cash.Proof.z q190 q213 q214 (@RankCircuits.Cash.Proof.azr ℝ q5 q190)
     have q216 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q51 (⟨0, 1500000, 0⟩) (⟨1500000, 0, 0⟩) rfl
     have q217 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q216 (@RankCircuits.Cash.Proof.azr ℝ q5 q84)
     have q218 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q113 q217 (@RankCircuits.Cash.Proof.azl ℝ q5 q84)
     have q219 := @RankCircuits.Cash.Proof.both ℝ _ q25 q140 q44 q208 RankCircuits.Cash.Proof.z q84 q84 q39 q218 (@RankCircuits.Cash.Proof.azl ℝ q5 q84)
     have q220 := @RankCircuits.Cash.Proof.both ℝ _ q141 q142 q193 q210 q190 q84 (RankCircuits.Cash.Proof.node q190 q84) q215 q219 (@RankCircuits.Cash.Proof.aj ℝ q5 q190 q84)
     have q222 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q223 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q224 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q222 q223 q40
     have q226 := fun (q1 : ¬q3 ≤ 2 * s.q) => have q73 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q72 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q74 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q67 q73
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.left1 ℝ _ q25 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q25 _))
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q118 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q74 q108 q117 :); have q120 := (fun
       (q50 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q43 q44)) => have q119 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q50 q118
       (@RankCircuits.Cash.Proof.both ℝ _ q43 q44 _ q25 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q31 _ q110 _ _ _ q22 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q28 _ _ rfl) q40) q61 q40) :); (RankCircuits.Cash.Proof.hfalse q119 :) :);
       have q121 := (Or.resolve_right (Or.imp q36 q48 (And.right (And.right q49))) q120 :); have q134 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q73 q133 (@RankCircuits.Cash.Proof.both ℝ _ q110 _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ q110 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q144 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q121 q134 q143 :);
       have q221 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q144 q212 q220 :); have q225 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q20 q221 q224 :);
       (RankCircuits.Cash.Proof.hfalse q225 :)
     exact Classical.byContradiction q226)

lemma rate_ratio : L.α = B.load * L.β := by
  have := g.block.Rx_pos
  have := g.block.Ry_pos
  have := g.block.t_pos
  simp only [α,β,Block.load,dens,wy,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,div_pow,dim]
  field_simp

lemma wet : L.chunk.Wet (L.facet a).r s.q := by
  have hq : 0 < 1-s.q := by (set_option backward.isDefEq.respectTransparency false in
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
                             let q17 := RankCircuits.Cash.Proof.pre s.q (nat_lit 1) RankCircuits.Cash.Proof.eps
                             have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q19 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 s.q) q18
                             have q20 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
                             have q21 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (Eq.trans q4 q16) q19 q20
                             have q22 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q21 (Spec.Valid.q_le (spec g))
                             have q23 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                             have q24 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨999999, 0, 999999⟩) rfl
                             have q25 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨999999, 0, 999999⟩) (⟨999999, 0, 999999⟩) q6 rfl
                             have q26 := @RankCircuits.Cash.Proof.hmul _ q2 _ _ _ _ _ q23 q24 q25
                             have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q28 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q29 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                             have q30 := @RankCircuits.Cash.Proof.both _ q2 _ _ _ _ _ _ _ q27 q28 q29
                             have q31 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
                             have q32 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q19 q31
                             have q33 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ q32 q30
                             have q34 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17))
                             have q35 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q33 q34
                             have q37 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨999999, 0, 999999⟩) (⟨0, 1, 0⟩) (⟨0, 1, 999999⟩) rfl
                             have q38 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17)
                             have q39 := @RankCircuits.Cash.Proof.right0 _ q2 _ _ _ _ _ q37 q38
                             have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) rfl
                             have q42 := @RankCircuits.Cash.Proof.both _ q2 _ _ _ _ _ _ _ q41 q28 q29
                             have q44 := fun (q1 : ¬0 < 1 - s.q) => have q36 := (@RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q35 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                               have q40 := (@RankCircuits.Cash.Proof.hadd _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q26 q36 q39 :); have q43 := (@RankCircuits.Cash.Proof.hadd _ q2 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q22 q40 q42 :);
                               (@RankCircuits.Cash.Proof.hfalse _ q2 q43 :)
                             exact Classical.byContradiction q44)
  have pa : 0 < L.α := mul_pos (mul_pos hq (dens_pos _ g.block.Rx_pos))
    (Finset.prod_pos fun _ _ => g.wx_pos _)
  have pb : 0 < L.β := mul_pos (mul_pos hq (dens_pos _ g.block.Ry_pos))
    (Finset.prod_pos fun _ _ => g.wy_pos _)
  refine ⟨g.spec.q_pos,by (set_option backward.isDefEq.respectTransparency false in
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
                           let q18 := RankCircuits.Cash.Proof.pre s.q (nat_lit 1) RankCircuits.Cash.Proof.eps
                           have q19 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q20 := @RankCircuits.Cash.Proof.normNeg _ q3 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 s.q) q19
                           have q21 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q18)
                           have q22 := @RankCircuits.Cash.Proof.normSub _ q3 _ _ _ _ _ (Eq.trans q5 q17) q20 q21
                           have q23 := @RankCircuits.Cash.Proof.certify _ q3 RankCircuits.Cash.Proof.Kind.ge _ _ _ q22 (Spec.Valid.q_le (spec g))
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
                           have q36 := @RankCircuits.Cash.Proof.normSub _ q3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 s.q) q34 q35
                           have q38 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨9999, 0, 999999⟩) (⟨0, 1, 99⟩) (⟨0, 1, 999999⟩) rfl
                           have q39 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q18)
                           have q40 := @RankCircuits.Cash.Proof.right0 _ q3 _ _ _ _ _ q38 q39
                           have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) rfl
                           have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q44 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                           have q45 := @RankCircuits.Cash.Proof.both _ q3 _ _ _ _ _ _ _ q42 q43 q44
                           have q47 := fun (q1 : ¬s.q ≤ 1 / 100) => have q37 := (@RankCircuits.Cash.Proof.certify _ q3 RankCircuits.Cash.Proof.Kind.gt _ _ _ q36 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                             have q41 := (@RankCircuits.Cash.Proof.hadd _ q3 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q27 q37 q40 :); have q46 := (@RankCircuits.Cash.Proof.hadd _ q3 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q23 q41 q45 :);
                             (@RankCircuits.Cash.Proof.hfalse _ q3 q46 :)
                           exact Classical.byContradiction q47),?_,fun hn =>
    Or.inr ⟨_,_,pa,pb,fun _ _ => rfl,fun _ _ => rfl,g.size,?_⟩⟩
  · rintro (_ | _)
    · exact pa
    · exact pb
  · rw [g.rate_ratio, add_comm,← one_add_mul,← mul_assoc,mul_comm _ (1+B.load)]
    exact mul_le_mul_of_nonneg_right (g.rows hn) pb.le

lemma facet : (L.facet a).Good s.tint :=
  ⟨g.wet _,fun _ _ => g.gx ..,fun _ _ => g.gy ..,fun _ _ => g.gz ..,
    fun _ _ _ => g.block.match_edge ..,
    fun _ _ _ _ hp _ hq =>
      ⟨add hp hq,g.block.score_eq _ _ _ _ (g.x_dom hp) _ (g.y_dom hq)
        (g.z_dom (add hp hq)),L.add_score ..⟩⟩

end Good
end Grid
end ACT
end OAI.NumberTheory.EllipticRank.Apex
