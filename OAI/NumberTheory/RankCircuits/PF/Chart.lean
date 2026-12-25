-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.Scene.Prices
public import OAI.NumberTheory.RankCircuits.PF.Calibration

/-! Finite footprints; markets calibrated on visible names. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]


structure Chart (S : Scene) where
  V : Finset S.Site
  H : Finset ℝ
  R : ℝ
  ε : ℝ
  d : V → V → ℝ
  P : Market V (V ⊕ H)
  big : 2 ≤ R
  pos : 0 < ε
  small : ε < 1
  left : S.core (-R) ∈ V
  right : S.core R ∈ V
  named (x : H) : S.core x ∈ V
  lo (x : H) : -R < x.val
  hi (x : H) : x.val < R - 1
  exact_d (x y : V) (r) : Scene.Step x.val y.val r → d x y = r
  inc : P.inc = Sum.inl
  calibrated : Calibrated P d (ε/100)

namespace Chart

open scoped Classical
variable (C : Chart S)


def L : C.V := ⟨_,C.left⟩
def U : C.V := ⟨_,C.right⟩

abbrev Site := C.V ⊕ C.H

instance : Nonempty C.V := ⟨C.L⟩

def A := 2*C.R - C.ε

lemma Apos : 0 < C.A := by (set_option backward.isDefEq.respectTransparency false in
                            let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                            let q3 := Cash.Proof.pre C.ε 1 Cash.Proof.eps
                            have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 C.ε) q4
                            have q6 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                            have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q5 q6
                            have q8 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q7 (@small S C)
                            have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                            have q10 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨3, 0, 0⟩) rfl) q9
                            let q11 := Cash.Proof.pre C.R 1 Cash.Proof.eps
                            have q12 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q11) rfl
                            have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 2) (@Cash.Proof.normAtom ℝ q2 C.R) q12
                            have q14 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                            have q15 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q16 := @Cash.Proof.cLeaf ℝ q2 q11 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                            have q17 := Cash.Proof.both _ _ _ _ _ _ _ q15 q16 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                            have q18 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ q13 q5 q14) q17
                            have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q18 (@Cash.Proof.azl ℝ _ _)
                            have q22 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                            have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 2) q22
                            have q24 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                            have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 C.R) q23 q24
                            have q26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 (@big S C)
                            have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                            have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q11) rfl
                            have q29 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 4, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q11)
                            have q30 := Cash.Proof.hmul _ _ _ _ _ q26 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q27 q28 q29)
                            have q31 := @Cash.Proof.cLeaf ℝ q2 q11 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q32 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨3, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q33 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                            have q34 := @Cash.Proof.azr ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q3))
                            have q35 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q32 q33) q31 q34
                            have q37 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q38 := Cash.Proof.both _ _ _ _ _ _ _ q37 q15 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                            have q40 := fun (q1 : ¬0 < A C) => have q20 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 (Cash.Proof.negLT _ _ _ q1) :); have q21 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q10 q20
                              (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q36 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q21 q30 q35 :);
                              have q39 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q36 q38 :); (Cash.Proof.hfalse q39 :)
                            exact Classical.byContradiction q40)

lemma length : C.d C.L C.U = 2*C.R := by
  rw [C.exact_d C.L C.U _ (Scene.Step.core (-C.R) C.R), Real.dist_eq]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := -C.R - C.R
   let q3 := |q2|
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q7 := Cash.Proof.pre C.R 1 Cash.Proof.eps
   have q8 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 C.R) q8
   have q10 := @Cash.Proof.aLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q11 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q12 := @Cash.Proof.cLeaf ℝ q6 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q12
   let q14 := Cash.Proof.leaf ⟨0, 2, 0⟩ q7
   let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   have q16 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q9 q9 q10) q13 (@Cash.Proof.aj ℝ q6 q14 q15)
   have q18 := fun (q5 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q16 q5
   have q20 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q21 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ q9 q9 q10) q20
   let q22 := Cash.Proof.leaf ⟨2, 0, 0⟩ q7
   have q23 := Cash.Proof.normSub _ _ _ _ _ q21 q13 (@Cash.Proof.aj ℝ q6 q22 q15)
   have q25 := fun (q19 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q23 q19
   have q26 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q2))
   let q28 := Cash.Proof.node q22 q15
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q7) rfl
   have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.normAtom ℝ q6 C.R) q30
   have q32 := Cash.Proof.normSub _ _ _ _ _ q31 q13 (@Cash.Proof.aj ℝ q6 q22 q15)
   have q33 := fun (q29 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 (2 * C.R)) => Cash.Proof.certify _ _ _ _ q32 q29
   have q35 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (Cash.Proof.normNeg _ _ _ q31 q35) (@Cash.Proof.ajs ℝ _ _ q14)
   have q37 := fun (q34 : Cash.Proof.cmp Cash.Proof.Kind.gt (2 * C.R) q3) => Cash.Proof.certify _ _ _ _ q36 q34
   have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ q14 _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normNeg ℝ _ _ q22 q14 q21 q35) (@Cash.Proof.ajs ℝ _ _ q14)) (And.left q26)
   have q40 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q11) (@Eq.refl Bool true)
   have q42 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) (Cash.Proof.leaf ⟨1, 0, 1⟩ q11)
   have q43 := Cash.Proof.hmul _ _ _ _ _ q39 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q40 q41 q42)
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q11) rfl
   let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
   have q47 := Cash.Proof.mulL _ _ _ _ _ _ q44 q45 (@Cash.Proof.aj ℝ q6 q14 q46)
   have q48 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q43 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q47
   have q49 := @Cash.Proof.cLeaf ℝ q6 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q50 := Cash.Proof.both _ _ _ _ _ _ _ q35 q49 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q52 := fun (q38 : Cash.Proof.Holds Cash.Proof.Kind.gt q28) => have q51 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q38 q48 q50 :); (Cash.Proof.hfalse q51 :)
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q60 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl) q59
   have q61 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q62 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 2) q61
   have q63 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
   have q64 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 C.R) q62 q63
   have q65 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q64 (@big S C)
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
   let q68 := Cash.Proof.leaf ⟨4, 0, 0⟩ q7
   have q69 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 8, 0⟩ Cash.Proof.eps) q68
   have q70 := Cash.Proof.hmul _ _ _ _ _ q65 (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q66 q67 q69)
   have q71 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q72 := Cash.Proof.right0 _ _ _ _ _ q71 (@Cash.Proof.azl ℝ q6 q68)
   have q73 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q60 q70 q72
   have q74 := @Cash.Proof.aLeaf ℝ q6 q7 (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q75 := @Cash.Proof.right0 ℝ _ q14 q46 q68 q22 (Cash.Proof.node q22 q46) q74 (@Cash.Proof.aj ℝ q6 q22 q46)
   have q77 := Cash.Proof.both _ _ _ _ _ _ _ q20 q49 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q79 := fun (q1 : ¬q3 = 2 * C.R) => have q53 := (Or.resolve_left (Or.imp q33 q37 (Cash.Proof.neCases _ _ _ q1)) q52 :); have q54 := (Cash.Proof.hmul _ _ _ _ _ q53 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q40 q41 q42) :); have q55 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q54 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q47 :); have q57 := (fun (q27 : Cash.Proof.Holds Cash.Proof.Kind.eq q28) =>
     have q56 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q27 q55 q50 :); (Cash.Proof.hfalse q56 :) :); have q58 := (Or.resolve_right (Or.imp q18 q25 (And.right q26)) q57 :);
     have q76 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q73 q53 q75 :); have q78 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q58 q76 q77 :); (Cash.Proof.hfalse q78 :)
   exact Classical.byContradiction q79)

def visible (x : S.Site) : C.V := if h : x ∈ C.V then ⟨x,h⟩ else C.L

lemma visible_val (x : S.Site) (h : x ∈ C.V) : (C.visible x).val = x := by
  simp [visible,h]

def name (x : S.Site) : C.Site :=
  if h : x.1 ∈ C.H ∧ x ∈ Set.range S.core then Sum.inr ⟨x.1,h.1⟩
  else Sum.inl (C.visible x)

lemma name_core (x : ℝ) (h : x ∈ C.H) : C.name (S.core x) = Sum.inr ⟨x,h⟩ := by
  rw [name,dif_pos (show (S.core x).1 ∈ C.H ∧ _ from ⟨h,x,rfl⟩)]
  rfl

lemma name_off (x : S.Site) (h : x ∉ Set.range S.core) :
    C.name x = Sum.inl (C.visible x) := by simp [name,h]


set_option maxHeartbeats 4000000 in
lemma exists_chart (h : S.ModularPrices) (s : Finset S.Site) (H : Finset ℝ)
    (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Chart S, s ⊆ C.V ∧ C.H = H ∧ r ≤ C.R ∧ C.ε * C.R ≤ δ := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun x : H => |x.val|)).bddAbove
  let R := max (max r 2) (b+2)
  have big : 2 ≤ R := by (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                          have q4 := And.left (@Cash.Rules.max_rule ℝ q3 (max r 2) (b + 2))
                          have q5 := @Cash.Proof.normAtom ℝ q3 (max (max r 2) (b + 2))
                          have q6 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (max r 2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (max r 2)) q6
                          have q8 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (max (max r 2) (b + 2)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max r 2) 1 Cash.Proof.eps))
                          have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q5 q7 q8) q4
                          have q10 := And.left (And.right (@Cash.Rules.max_rule ℝ q3 r 2))
                          have q11 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                          have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q11
                          have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (max r 2)) q12 (@Cash.Proof.ajs ℝ _ _ _)
                          have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 q10
                          have q15 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (max (max r 2) (b + 2)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q16 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max (max r 2) (b + 2)) 1 Cash.Proof.eps))
                          have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (Cash.Proof.normNeg _ _ _ q5 q15) q16
                          have q21 := fun (q1 : ¬2 ≤ R) => have q18 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q17 (Cash.Proof.negLE _ _ _ q1) :); have q19 := (Cash.Proof.hadd _ _ _ _ _ q14 q18 (@Cash.Proof.right0 ℝ _ _ _ _ _ _
                            (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q20 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q19
                            (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q15 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q20 :)
                          exact Classical.byContradiction q21)
  let ε := min (1/2) (δ/R)
  have pos : 0 < ε := by (set_option backward.isDefEq.respectTransparency false in
                          let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                          have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          let q5 := δ / R
                          have q6 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                          have q7 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q6
                          have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                          have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q7 q8
                          let q10 := Cash.Proof.pre (min (1 / 2) q5) 1 Cash.Proof.eps
                          have q11 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (min (1 / 2) q5)) q11
                          let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                          have q14 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q13
                          have q15 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 2) q9) q12 q14
                          have q17 := fun (q2 : min (1 / 2) q5 = 1 / 2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q15 q2
                          let q19 := max (max r 2) (b + 2)
                          let q20 := q19⁻¹
                          let q21 := Cash.Proof.pre q20 1 Cash.Proof.eps
                          have q22 := Cash.Proof.preL δ _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q21)
                          have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 (@Eq.refl Bool true)
                          have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 δ) (@Cash.Proof.normAtom ℝ q3 q20) q23
                          have q25 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ δ _) q24) q12 (@Cash.Proof.aj ℝ _ _ q13)
                          have q27 := fun (q18 : min (1 / 2) q5 = q5) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q25 q18
                          have q28 := And.right (And.right (@Cash.Rules.min_rule ℝ q3 (1 / 2) q5))
                          have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                          have q31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q10) (@Eq.refl Bool true)
                          let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                          have q33 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q32
                          have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q3 q10) rfl
                          have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q10) rfl
                          have q40 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q10) (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q13 (Cash.Proof.node
                            (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q13) q8 q39 q14
                          have q42 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                          have q43 := Cash.Proof.both _ _ _ _ _ _ _ q42 q11 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                          let q46 := Cash.Proof.pre δ 1 q21
                          have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q46) (@Eq.refl Bool true)
                          have q48 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q46) q32
                          have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                          have q51 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps))
                          have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 δ) q50 q51
                          have q53 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q52 hδ
                          have q56 := fun (q54 : 0 < q20) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q20 _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q20) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3)
                            (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q54
                          let q58 := Cash.Proof.pre q19 1 Cash.Proof.eps
                          have q59 := @Cash.Proof.cLeaf ℝ q3 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q60 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q19) q59
                          let q61 := Cash.Proof.leaf ⟨0, 1, 0⟩ q58
                          have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q60 (@Cash.Proof.azl ℝ q3 q61)
                          have q64 := fun (q57 : q19 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q62 q57
                          have q65 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 q19))
                          have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                          have q68 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q67
                          have q69 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                          have q70 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q69
                          have q71 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q19) q70 (@Cash.Proof.ajs ℝ _ _ _)
                          have q72 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q71 big
                          have q73 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q68 q72 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q69 (@Cash.Proof.azl ℝ _ _))
                          have q74 := @Cash.Proof.cLeaf ℝ q3 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q76 := fun (q66 : Cash.Proof.Holds Cash.Proof.Kind.ge q61) => have q75 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q66 q73 q74 :); (Cash.Proof.hfalse q75 :)
                          have q77 := Or.resolve_right (Or.imp q56 q64 (And.left q65)) q76
                          have q80 := fun (q1 : ¬0 < ε) => have q36 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q13 q13 (@Cash.Proof.normZero ℝ _) q12 (@Cash.Proof.azl ℝ _ q13))
                            (Cash.Proof.negLT _ _ _ q1) :); have q37 := (Cash.Proof.hmul _ _ _ _ _ q36 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q35 :); have q38 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hpos ℝ q3
                            (⟨1, 0, 0⟩) rfl) q37 (@Cash.Proof.aj ℝ _ _ _) :); have q41 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q38 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q40 :); have q45 := (fun
                            (q29 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q13)) => have q34 := (Cash.Proof.heqMul _ _ _ q29 (Cash.Proof.mulL _ _ _ _ _ _ q30 q31 q33) :);
                            have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q34 q41 q43 :); (Cash.Proof.hfalse q44 :) :); have q49 := (Cash.Proof.heqMul _ _ _ (Or.resolve_left (Or.imp q17 q27 q28) q45)
                            (Cash.Proof.mulL _ _ _ _ _ _ q47 q31 q48) :); have q78 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q53 q77 q23) q36 (@Cash.Proof.aj ℝ _ _ q13) :);
                            have q79 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q49 q78 (@Cash.Proof.both ℝ _ _ q32 _ q13 _ _ _ (@Cash.Proof.cLeaf ℝ _ q46 _ _ (@Eq.refl Bool true)) q11 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :);
                            (Cash.Proof.hfalse q79 :)
                          exact Classical.byContradiction q80)

  let V := insert (S.core (-R)) (insert (S.core R) (s ∪ H.image S.core))
  let L : V := ⟨S.core (-R),by simp [V]⟩
  let U : V := ⟨S.core R,by simp [V]⟩
  obtain ⟨d,hd,ex⟩ := h V
  have hs : 0 < ∑ e : V × V, d e.1 e.2 := by
    obtain ⟨_,p,_,eq⟩ := hd
    apply Finset.sum_pos'
    · intro e _
      rw [eq]; exact p.width_nonneg _ (by simp)
    · refine ⟨(L,U),Finset.mem_univ _,?_⟩
      rw [ex L U _ (Scene.Step.core (-R) R),Real.dist_eq]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |-R - R| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (|-R - R|)) q3
       have q5 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |-R - R| 1 Cash.Proof.eps))
       have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q4 q5
       have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
       have q9 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl) q8
       have q10 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 2) q10
       have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q13 := @Cash.Proof.normAtom ℝ q2 (max (max r 2) (b + 2))
       have q14 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (max (max r 2) (b + 2)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
       have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q13 q11 q14) big
       have q16 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
       have q17 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (max (max r 2) (b + 2)) 1 Cash.Proof.eps)
       have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q17 (@Eq.refl Bool true)
       have q19 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 4, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (max (max r 2) (b + 2)) 1 Cash.Proof.eps))
       have q20 := Cash.Proof.hmul _ _ _ _ _ q15 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q16 q18 q19)
       have q21 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q9 q20 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _))
       have q22 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (max (max r 2) (b + 2)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q23 := @Cash.Proof.aLeaf ℝ q2 (Cash.Proof.pre (max (max r 2) (b + 2)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
       have q24 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q13 q22) (Cash.Proof.normNeg _ _ _ q13 q22) q23
       have q25 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (max (max r 2) (b + 2)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q26 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (max (max r 2) (b + 2)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
       have q27 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q24 q25) q26
       have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|-R - R|)) q27 (@Cash.Proof.ajs ℝ _ _ _)
       have q29 := And.right (And.right (@Cash.Rules.abs_rule ℝ q2 (-R - R)))
       have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 (And.left q29)
       have q31 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q21 q30 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q26 (@Cash.Proof.azl ℝ _ _))
       have q32 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |-R - R| 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q34 := fun (q1 : ¬0 < |-R - R|) => have q7 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 (Cash.Proof.negLT _ _ _ q1) :); have q33 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q31 q32 :); (Cash.Proof.hfalse q33 :)
       exact Classical.byContradiction q34)

  have : Nonempty V := ⟨L⟩
  obtain ⟨P,i,cal⟩ := calibrate (Sum.inl : V → V ⊕ H)
    ⟨Sum.elim id (fun _ => L),rfl⟩ hd hs (by (set_option backward.isDefEq.respectTransparency false in
                                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                              let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                              have q4 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                              have q5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 100) q4
                                              have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              have q7 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (min (1 / 2) (δ / R)) 1 Cash.Proof.eps)
                                              have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) q7 (@Eq.refl Bool true)
                                              have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (min (1 / 2) (δ / R))) q5 q8
                                              have q10 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (min (1 / 2) (δ / R)) 1 Cash.Proof.eps) (⟨1, 0, 99⟩) (⟨0, 1, 99⟩) rfl
                                              have q11 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 ε 100) q9) q10
                                              have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q11 (@Cash.Proof.azl ℝ _ _)
                                              have q14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (min (1 / 2) (δ / R))) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) pos
                                              have q15 := Cash.Proof.hmul _ _ _ _ _ q14 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 99⟩) rfl) q8
                                              have q17 := fun (q1 : ¬0 < ε / 100) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (Cash.Proof.negLT _ _ _ q1) :);
                                                have q16 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q15 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) :); (Cash.Proof.hfalse q16 :)
                                              exact Classical.byContradiction q17) : 0 < ε/100)

  have named (x : H) : S.core x ∈ V := by
    have : S.core x ∈ H.image S.core := Finset.mem_image_of_mem _ x.property
    simp only [V, Finset.mem_insert, Finset.mem_union,this,or_true]
  have bx (x : H) : |x.val| ≤ b := hb (Set.mem_range_self x)
  refine ⟨⟨V,H,R,ε,d,P,big,pos,by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   have q4 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                   have q5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 2) q4
                                   have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                   have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q5 q6
                                   have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (min (1 / 2) (δ / R)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (min (1 / 2) (δ / R))) q8
                                   have q10 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (min (1 / 2) (δ / R)) 1 Cash.Proof.eps))
                                   have q11 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 1 2) q7) q9 q10
                                   have q12 := And.left (@Cash.Rules.min_rule ℝ q2 (1 / 2) (δ / R))
                                   have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 q12
                                   have q14 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) q6
                                   have q15 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q15
                                   have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (min (1 / 2) (δ / R))) q16 (@Cash.Proof.ajs ℝ _ _ _)
                                   have q19 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                   have q20 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (min (1 / 2) (δ / R)) 1 Cash.Proof.eps))
                                   have q23 := fun (q1 : ¬ε < 1) => have q18 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 (Cash.Proof.negLT _ _ _ q1) :); have q21 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q14 q18
                                     (Cash.Proof.right0 _ _ _ _ _ q19 q20) :); have q22 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q21 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                     (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q22 :)
                                   exact Classical.byContradiction q23),L.prop,U.prop,named,
    fun x => by (set_option backward.isDefEq.respectTransparency false in
                 let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                 have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                 have q4 := @Cash.Proof.normAtom ℝ q2 (max (max r 2) (b + 2))
                 have q5 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                 have q6 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q7 := Cash.Proof.both _ _ _ _ _ _ _ q5 q6 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                 have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ b _ _ _ _ (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.ajs ℝ _ _ _)) q7
                 let q9 := Cash.Proof.pre (max (max r 2) (b + 2)) 1 Cash.Proof.eps
                 let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                 have q11 := @Cash.Proof.ajs ℝ q2 q10 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                 have q12 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q10) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                 have q13 := @Cash.Proof.normSub _ q2 _ _ _ _ _ q4 q8 (Cash.Proof.right0 _ _ _ _ _ q11 q12)
                 have q14 := And.right (@Cash.Rules.max_rule ℝ q2 (max r 2) (b + 2))
                 have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (And.left q14)
                 have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                 have q17 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q16
                 let q18 := Cash.Proof.pre x.val 1 Cash.Proof.eps
                 have q19 := @Cash.Proof.cLeaf ℝ q2 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 x.val) q19
                 have q21 := @Cash.Proof.cLeaf ℝ q2 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|x.val|)) (Cash.Proof.normNeg _ _ _ q20 q21) (@Cash.Proof.aj ℝ _ _ _)
                 have q23 := And.right (And.right (@Cash.Rules.abs_rule ℝ q2 x.val))
                 have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 (And.left q23)
                 have q25 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q17 q24 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                 have q26 := @Cash.Proof.cLeaf ℝ q2 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                 have q28 := @Cash.Proof.normNeg ℝ _ (max (max r 2) (b + 2)) q10 q27 q4 q26
                 have q29 := @Cash.Proof.aj ℝ q2 q27 (Cash.Proof.leaf ⟨0, 1, 0⟩ q18)
                 have q31 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |x.val| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (|x.val|)) q31
                 let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
                 have q34 := @Cash.Proof.ajs ℝ q2 q33 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |x.val| 1 Cash.Proof.eps))
                 have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q32 q34
                 have q36 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q35 (bx x)
                 have q38 := Cash.Proof.right0 _ _ _ _ _ q19 (@Cash.Proof.azl ℝ q2 q33)
                 have q39 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q27
                 have q40 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                 have q41 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q31 q40) q39
                 have q42 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q27) q33
                 have q45 := fun (q1 : ¬-R < x.val) => have q30 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q28 q20 q29) (Cash.Proof.negLT _ _ _ q1) :); have q37 := (Cash.Proof.hadd _ _ _ _ _ q30 q36
                   (@Cash.Proof.both ℝ _ q27 _ _ q33 _ _ _ (@Cash.Proof.ajs ℝ _ q27 _) (@Cash.Proof.aj ℝ _ _ q33) (@Cash.Proof.aj ℝ _ _ _)) :); have q43 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q25 q37
                   (Cash.Proof.both _ _ _ _ _ _ _ q41 q38 q42) :); have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15 q43 (@Cash.Proof.both ℝ _ _ _ _ q33 _ _ _ (@Cash.Proof.both ℝ _ _ q10 _ q27 _ _ _
                   (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q26 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q44 :)
                 exact Classical.byContradiction q45),fun x => by (set_option backward.isDefEq.respectTransparency false in
                                                                   let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                   have q4 := @Cash.Proof.normAtom ℝ q2 (max (max r 2) (b + 2))
                                                                   have q5 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                   have q6 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q7 := Cash.Proof.both _ _ _ _ _ _ _ q5 q6 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                   have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ b _ _ _ _ (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.ajs ℝ _ _ _)) q7
                                                                   let q9 := Cash.Proof.pre (max (max r 2) (b + 2)) 1 Cash.Proof.eps
                                                                   let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                                   have q11 := @Cash.Proof.aj ℝ q2 q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                                                                   have q12 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.node q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)))
                                                                   have q13 := @Cash.Proof.normSub _ q2 _ _ _ _ _ q4 q8 (Cash.Proof.right1 _ _ _ _ _ q11 q12)
                                                                   have q14 := And.right (@Cash.Rules.max_rule ℝ q2 (max r 2) (b + 2))
                                                                   have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (And.left q14)
                                                                   have q16 := And.left (And.right (@Cash.Rules.abs_rule ℝ q2 x.val))
                                                                   have q17 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x.val 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 x.val) q17
                                                                   have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|x.val|)) q18 (@Cash.Proof.aj ℝ _ _ _)
                                                                   have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 q16
                                                                   have q21 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q20 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                   have q22 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q22
                                                                   have q24 := @Cash.Proof.ajs ℝ q2 q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                   have q25 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q26 := @Cash.Proof.cLeaf ℝ q2 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q27 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                     ⟨0, 1, 0⟩ q9) Cash.Proof.z Cash.Proof.z Cash.Proof.z q25 q26 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                   have q28 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ q4 q23 q24) q27
                                                                   have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 x.val) q28 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                                   have q31 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre x.val 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                   have q32 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                   let q33 := Cash.Proof.pre |x.val| 1 Cash.Proof.eps
                                                                   have q34 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q33)
                                                                   let q35 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q33)
                                                                   have q36 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q32 q34) q31 (@Cash.Proof.azr ℝ q2 q35)
                                                                   have q37 := @Cash.Proof.aj ℝ q2 q35 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                                                                   have q39 := @Cash.Proof.cLeaf ℝ q2 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                   have q40 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (|x.val|)) q39
                                                                   have q41 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q33)
                                                                   have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q40 q41
                                                                   have q43 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q42 (bx x)
                                                                   have q46 := fun (q1 : ¬x.val < R - 1) => have q30 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q29 (Cash.Proof.negLT _ _ _ q1) :);
                                                                     have q38 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q21 q30 (Cash.Proof.right0 _ _ _ _ _ q36 q37) :); have q44 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q38 q43
                                                                     (@Cash.Proof.both ℝ _ q35 _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q39 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                                     have q45 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15 q44 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                                     (@Cash.Proof.both ℝ _ q10 _ _ _ _ _ _ q26 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :);
                                                                     (Cash.Proof.hfalse q45 :)
                                                                   exact Classical.byContradiction q46),ex,i,cal⟩,
    (show s ⊆ V from fun x hx => by simp [V,hx]),rfl,
    (show r ≤ R by (set_option backward.isDefEq.respectTransparency false in
                    let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    have q4 := And.left (@Cash.Rules.max_rule ℝ q2 (max r 2) (b + 2))
                    have q5 := @Cash.Proof.normAtom ℝ q2 (max (max r 2) (b + 2))
                    have q6 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (max r 2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (max r 2)) q6
                    have q8 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (max (max r 2) (b + 2)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max r 2) 1 Cash.Proof.eps))
                    have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q5 q7 q8) q4
                    have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 r) q10
                    have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (max r 2)) q11 (@Cash.Proof.aj ℝ _ _ _)
                    have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (And.left (@Cash.Rules.max_rule ℝ q2 r 2))
                    have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (max (max r 2) (b + 2)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q15 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max (max r 2) (b + 2)) 1 Cash.Proof.eps))
                    have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 r) (Cash.Proof.normNeg _ _ _ q5 q14) q15
                    have q20 := fun (q1 : ¬r ≤ R) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (Cash.Proof.negLE _ _ _ q1) :); have q18 := (Cash.Proof.hadd _ _ _ _ _ q13 q17 (@Cash.Proof.right0 ℝ _ _ _ _ _ _
                      (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q19 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q18
                      (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q14 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q19 :)
                    exact Classical.byContradiction q20)),(show ε * R ≤ δ by (set_option backward.isDefEq.respectTransparency false in
                                                                              let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                              have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                              let q4 := max (max r 2) (b + 2)
                                                                              let q5 := q4⁻¹
                                                                              let q6 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                                                              have q7 := Cash.Proof.preL δ _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q6)
                                                                              have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 (@Eq.refl Bool true)
                                                                              have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 δ) (@Cash.Proof.normAtom ℝ q2 q5) q8
                                                                              let q10 := min (1 / 2) (δ / R)
                                                                              let q11 := Cash.Proof.pre q10 1 Cash.Proof.eps
                                                                              have q12 := @Cash.Proof.cLeaf ℝ q2 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                              have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 q10) q12
                                                                              let q14 := Cash.Proof.pre δ 1 q6
                                                                              have q15 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
                                                                              have q16 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ δ _) q9) q13 q15
                                                                              have q17 := And.right (@Cash.Rules.min_rule ℝ q2 (1 / 2) (δ / R))
                                                                              have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 (And.left q17)
                                                                              let q20 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                                              have q21 := @Cash.Proof.cLeaf ℝ q2 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                              have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 q4) q21
                                                                              let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
                                                                              have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q22 (@Cash.Proof.azl ℝ q2 q23)
                                                                              have q26 := fun (q19 : q4 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q24 q19
                                                                              have q28 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q6)
                                                                              have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                                                              have q30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q4) (@Cash.Proof.normAtom ℝ q2 q5) q29
                                                                              let q31 := Cash.Proof.pre q4 1 q6
                                                                              have q32 := @Cash.Proof.cLeaf ℝ q2 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                              have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q30 q32) (@Cash.Proof.aj ℝ _ _ _)
                                                                              have q35 := fun (q27 : q4 * q5 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q33 q27
                                                                              have q36 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 q4))
                                                                              have q38 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                              have q39 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 2) q38
                                                                              have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                              have q41 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q39 q40
                                                                              have q42 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 1 2) q41) q13 (@Cash.Proof.aj ℝ _ _ _)
                                                                              have q43 := And.left (@Cash.Rules.min_rule ℝ q2 (1 / 2) (δ / R))
                                                                              have q44 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q42 q43
                                                                              have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                              have q46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q2 q11) (@Eq.refl Bool true)
                                                                              have q47 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 4, 0⟩ q11)
                                                                              have q48 := Cash.Proof.hmul _ _ _ _ _ q44 (@Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q45 q46 q47)
                                                                              have q49 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                              have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 2) q49
                                                                              have q51 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q4) q50 (@Cash.Proof.ajs ℝ _ _ _)
                                                                              have q52 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q51 big
                                                                              have q53 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q48 q52 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q49 (@Cash.Proof.azl ℝ _ _))
                                                                                (@Cash.Proof.aj ℝ _ _ _))
                                                                              have q54 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q10 _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q10) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                                (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) pos
                                                                              have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q11) rfl
                                                                              have q56 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                                ⟨4, 0, 0⟩ q11) q54 (@Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl) q55
                                                                              have q57 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q53 q56 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q11 _ _
                                                                                (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
                                                                              have q58 := @Cash.Proof.cLeaf ℝ q2 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                              have q60 := fun (q37 : Cash.Proof.Holds Cash.Proof.Kind.eq q23) => have q59 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q37 q57 q58 :);
                                                                                (Cash.Proof.hfalse q59 :)
                                                                              have q61 := Or.resolve_left (Or.imp q26 q35 (And.right (And.right q36))) q60
                                                                              have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q11) (@Eq.refl Bool true)
                                                                              have q63 := @Cash.Proof.preR ℝ _ q10 q31 Cash.Proof.eps q31 1 (@Cash.Proof.epsR ℝ q2 q31)
                                                                              have q64 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q63 (@Eq.refl Bool true)
                                                                              let q65 := Cash.Proof.pre q10 1 q31
                                                                              have q66 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 1, 0⟩ q65)
                                                                              have q67 := Cash.Proof.heqMul _ _ _ q61 (Cash.Proof.mulL _ _ _ _ _ _ q62 q64 q66)
                                                                              have q68 := @Cash.Proof.preL ℝ _ q10 Cash.Proof.eps q20 q20 1 (@Cash.Proof.epsL ℝ q2 q20)
                                                                              have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 (@Eq.refl Bool true)
                                                                              have q70 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q10) (@Cash.Proof.normAtom ℝ q2 q4) q69
                                                                              have q71 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre δ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                              have q72 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 δ) q71
                                                                              have q73 := Cash.Proof.normSub _ _ _ _ _ q70 q72 (@Cash.Proof.aj ℝ _ _ _)
                                                                              have q77 := fun (q75 : 0 < q5) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q5)
                                                                                (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q75
                                                                              have q80 := fun (q78 : q4 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 q78
                                                                              have q83 := fun (q81 : Cash.Proof.Holds Cash.Proof.Kind.ge q23) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q23 _ _ q81 q57 q58)
                                                                              have q84 := Or.resolve_right (Or.imp q77 q80 (And.left q36)) q83
                                                                              have q85 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q7 rfl
                                                                              have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q10 _ _ _ 1 q28) (@Eq.refl Bool true)
                                                                              have q87 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65) (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
                                                                              have q91 := fun (q1 : ¬ε * R ≤ δ) => have q74 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q73 (Cash.Proof.negLE _ _ _ q1) :);
                                                                                have q88 := (Cash.Proof.hmul _ _ _ _ _ q74 q84 (Cash.Proof.mulL _ _ _ _ _ _ q86 q85 q87) :); have q89 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q67 q88
                                                                                (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.cLeaf ℝ _ q65 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :);
                                                                                have q90 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q18 q89 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q11 _ _ (@Eq.refl Bool true))
                                                                                (@Cash.Proof.cLeaf ℝ _ q14 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q90 :)
                                                                              exact Classical.byContradiction q91))⟩

end Chart

structure Atlas (S : Scene) where
  u : Ultrafilter (Chart S)
  visible (x : S.Site) : ∀ᶠ C in u.toFilter, x ∈ C.V
  hidden (x : ℝ) : ∀ᶠ C in u.toFilter, x ∈ C.H
  large (r) : ∀ᶠ C in u.toFilter, r ≤ C.R
  precise (δ : ℝ) (h : 0 < δ) : ∀ᶠ C in u.toFilter, C.ε * C.R ≤ δ

lemma atlas (h : S.ModularPrices) : Nonempty (Atlas S) := by
  classical
  let I := Finset S.Site × Finset ℝ × ℝ
  choose C v hd l p using fun i : I =>
    Chart.exists_chart h i.1 i.2.1 i.2.2 (by (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := max 1 i.2.2
                                              let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                              have q6 := fun (q3 : 0 < q2⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q3
                                              have q8 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q8
                                              have q10 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                              have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q9 q10
                                              have q13 := fun (q7 : q2 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 q7
                                              have q14 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 q2))
                                              have q16 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)
                                              have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 (@Eq.refl Bool true)
                                              have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (@Cash.Proof.normAtom ℝ q4 (q2⁻¹)) q17
                                              have q19 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q20 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 1 q2) q18) q19
                                              have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q20 (@Cash.Proof.azl ℝ _ _)
                                              have q26 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q4) q26
                                              have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q27 (@Cash.Proof.ajs ℝ _ _ _)
                                              have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 (And.left (@Cash.Rules.max_rule ℝ q4 1 i.2.2))
                                              have q30 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) q29 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q26 (@Cash.Proof.azl ℝ _ _))
                                              have q32 := fun (q1 : ¬0 < 1 / q2) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 (@Cash.Proof.negLT ℝ _ _ _ q1) :); have q24 := (fun (q15 : Cash.Proof.Holds Cash.Proof.Kind.gt
                                                (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps))) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q15 q22 q19) :); have q25 := (Or.resolve_left (Or.imp q6 q13
                                                (And.left q14)) q24 :); have q31 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q25 q30 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) :); (Cash.Proof.hfalse q31 :)
                                              exact Classical.byContradiction q32) : 0 < 1 / max 1 i.2.2)
  let u : Ultrafilter I := Ultrafilter.of atTop
  have tails (i) : ∀ᶠ j in u.toFilter, i ≤ j := Ultrafilter.of_le _ (eventually_ge_atTop _)
  refine ⟨u.map C,fun x => ?_,fun x => ?_,fun r => ?_,fun δ hδ => ?_⟩

  · exact (tails ({x},∅,0)).mono fun i hi => v i (hi.1 (Finset.mem_singleton_self _))
  · change ∀ᶠ i in u.toFilter, x ∈ (C i).H
    simp only [hd]
    exact (tails (∅,{x},0)).mono fun i hi => hi.2.1 (Finset.mem_singleton_self _)
  · change ∀ᶠ i in u.toFilter, r ≤ (C i).R
    exact (tails (∅,∅,r)).mono fun i hi => le_trans hi.2.2 (l i)
  · change ∀ᶠ i in u.toFilter, (C i).ε * (C i).R ≤ δ
    filter_upwards [tails (∅,∅,δ⁻¹)] with i hi
    have : δ⁻¹ ≤ i.2.2 := hi.2.2
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q3 := max 1 i.2.2
     have q4 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q4
     have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q3) q5 (@Cash.Proof.ajs ℝ _ _ _)
     have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (And.left (@Cash.Rules.max_rule ℝ q2 1 i.2.2))
     have q8 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q7 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q4 (@Cash.Proof.azl ℝ _ _))
     let q9 := q3⁻¹
     let q10 := Cash.Proof.pre q9 1 Cash.Proof.eps
     have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q10) (@Eq.refl Bool true)
     have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normAtom ℝ q2 q9) q11
     have q13 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (C i).R 1 Cash.Proof.eps)
     have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL ((C i).ε) _ _ _ 1 q13) rfl
     have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ((C i).ε)) (@Cash.Proof.normAtom ℝ q2 ((C i).R)) q14
     let q16 := Cash.Proof.pre (C i).ε 1 (Cash.Proof.pre (C i).R 1 Cash.Proof.eps)
     have q17 := @Cash.Proof.cLeaf ℝ q2 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q18 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 1 q3) q12) (Cash.Proof.normNeg _ _ _ q15 q17) (@Cash.Proof.ajs ℝ _ _ _)
     have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 (p i)
     let q20 := Cash.Proof.pre q3 1 Cash.Proof.eps
     have q21 := Cash.Proof.preR ((C i).R) _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q20)
     have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR ((C i).ε) _ _ _ 1 q21) (@Eq.refl Bool true)
     have q23 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q10)
     have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
     let q25 := Cash.Proof.pre (C i).ε 1 (Cash.Proof.pre (C i).R 1 q20)
     let q26 := Cash.Proof.pre q3 1 q10
     have q27 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q25) (Cash.Proof.leaf ⟨1, 0, 0⟩ q26)
     have q28 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q8 q19 (Cash.Proof.mulR _ _ _ _ _ _ q22 q24 q27)
     let q29 := Cash.Proof.pre δ 1 Cash.Proof.eps
     have q30 := @Cash.Proof.cLeaf ℝ q2 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 δ) q30
     have q32 := Cash.Proof.normSub _ _ _ _ _ q15 q31 (@Cash.Proof.aj ℝ _ _ _)
     have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
     have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 δ) q34 (@Cash.Proof.azr ℝ q2 q35)
     have q37 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q36 hδ
     have q38 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre δ⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (δ⁻¹)) q38
     have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 i.2.2) q39 (@Cash.Proof.ajs ℝ _ _ _)
     have q41 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q40 this
     have q42 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre δ⁻¹ 1 Cash.Proof.eps)
     have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL δ _ _ _ 1 q42) rfl
     let q44 := Cash.Proof.pre i.2.2 1 Cash.Proof.eps
     have q45 := Cash.Proof.preL δ _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q44)
     have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
     have q47 := Cash.Proof.mulR _ _ _ _ _ _ q43 q46 (@Cash.Proof.ajs ℝ _ _ _)
     have q50 := @Cash.Proof.cLeaf ℝ q2 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q51 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
     have q52 := @Cash.Proof.normNeg ℝ _ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) q51 (@Cash.Proof.normAtom ℝ q2 q3) q50
     have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q52 (@Cash.Proof.azl ℝ q2 q51)
     have q55 := fun (q49 : q3 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q53 q49
     have q57 := @Cash.Proof.cLeaf ℝ q2 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q58 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q3) (@Cash.Proof.normAtom ℝ q2 q9) q24
     let q59 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
     have q60 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q59
     have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q58 q57) q60
     have q63 := fun (q56 : q3 * q9 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q61 q56
     have q64 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 q3))
     have q67 := fun (q65 : Cash.Proof.Holds Cash.Proof.Kind.eq q51) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q51 _ _ q65 q8 (@Cash.Proof.cLeaf ℝ _ q20 _ _ (@Eq.refl Bool true)))
     have q68 := Or.resolve_left (Or.imp q55 q63 (And.right (And.right q64))) q67
     have q69 := And.left (And.right (@Cash.Rules.max_rule ℝ q2 1 i.2.2))
     have q70 := @Cash.Proof.cLeaf ℝ q2 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q71 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 i.2.2) q70
     have q72 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) (Cash.Proof.leaf ⟨0, 1, 0⟩ q44)
     have q73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q3) q71 q72
     have q74 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q73 q69
     have q75 := Cash.Proof.preR δ _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q44)
     have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q75 rfl
     have q77 := Cash.Proof.preR δ _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q20)
     have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 rfl
     let q79 := Cash.Proof.pre δ 1 q20
     let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q79
     have q81 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre δ 1 q44)) q80
     have q82 := Cash.Proof.hmul _ _ _ _ _ q74 q37 (Cash.Proof.mulL _ _ _ _ _ _ q76 q78 q81)
     have q83 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q68 q82 (@Cash.Proof.left1 ℝ _ _ q59 _ _ _ (@Cash.Proof.right1 ℝ _ _ q80 q59 _ _ (@Cash.Proof.aj ℝ _ q59 q80) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q84 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre δ 1 q44) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
     have q86 := Cash.Proof.left1 _ _ _ _ _ q84 (@Cash.Proof.azr ℝ q2 q85)
     let q87 := Cash.Proof.node q59 q80
     have q88 := Cash.Proof.right0 _ _ _ _ _ q86 (@Cash.Proof.aj ℝ q2 q85 q87)
     let q89 := Cash.Proof.node q85 q87
     have q90 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q89
     let q91 := Cash.Proof.pre δ 1 (Cash.Proof.pre δ⁻¹ 1 Cash.Proof.eps)
     let q92 := Cash.Proof.leaf ⟨0, 1, 0⟩ q91
     let q93 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
     have q94 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q89) (Cash.Proof.node q92 q93)
     have q95 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q88 q90) q94
     have q98 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q31 (@Cash.Proof.azl ℝ q2 q93)
     have q100 := fun (q97 : δ = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q98 q97
     have q102 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q92
     have q103 := @Cash.Proof.cLeaf ℝ q2 q91 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q104 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q2 δ) (@Cash.Proof.normAtom ℝ q2 δ) (@Cash.Proof.normAtom ℝ q2 (δ⁻¹))
     have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL δ _ _ _ 1 q42) rfl
     have q106 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 δ) q104 q105
     have q107 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q106 q103) q102
     have q109 := fun (q101 : δ * δ⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q107 q101
     have q110 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 δ))
     have q112 := @Cash.Proof.cLeaf ℝ q2 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q114 := fun (q111 : Cash.Proof.Holds Cash.Proof.Kind.eq q93) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q111 q37 q112)
     have q115 := Or.resolve_left (Or.imp q100 q109 (And.right (And.right q110))) q114
     have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
     have q117 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q91) rfl
     have q118 := Cash.Proof.mulL _ _ _ _ _ _ q116 q117 (@Cash.Proof.aj ℝ _ _ _)
     have q119 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 q16) (@Eq.refl Bool true)
     have q120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q29) rfl
     let q121 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
     have q122 := Cash.Proof.mulR _ _ _ _ _ _ q119 q120 (@Cash.Proof.aj ℝ q2 q121 q35)
     have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR ((C i).ε) _ _ _ 1 q21) rfl
     have q124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q77 rfl
     let q125 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
     let q126 := Cash.Proof.leaf ⟨0, 1, 0⟩ q79
     have q127 := Cash.Proof.mulR _ _ _ _ _ _ q123 q124 (@Cash.Proof.ajs ℝ q2 q125 q126)
     have q128 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q121 q126) (Cash.Proof.node q125 q35)
     have q129 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q121 q126) (@Cash.Proof.ajs ℝ q2 q35 q125) q128
     have q132 := @Cash.Proof.cLeaf ℝ q2 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q133 := @Cash.Proof.left1 ℝ _ q59 q80 q126 Cash.Proof.z q59 q132 (@Cash.Proof.azr ℝ q2 q59)
     have q134 := @Cash.Proof.both ℝ _ q85 q87 q121 q126 Cash.Proof.z q59 q59 q17 q133 (@Cash.Proof.azl ℝ q2 q59)
     have q135 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q89 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q121 q126) Cash.Proof.z q59 q59 q4 q134 (@Cash.Proof.azl ℝ q2 q59)
     have q136 := @Cash.Proof.cLeaf ℝ q2 q91 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q137 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q91) q125 q92 Cash.Proof.z q125 q136 (@Cash.Proof.azl ℝ q2 q125)
     have q138 := Cash.Proof.both _ _ _ _ _ _ _ q137 q112 (@Cash.Proof.azr ℝ q2 q125)
     have q139 := Cash.Proof.both _ _ _ _ _ _ _ q135 q138 (@Cash.Proof.aj ℝ q2 q59 q125)
     have q142 := fun (q1 : ¬(C i).ε * (C i).R ≤ δ) => have q33 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q32 (Cash.Proof.negLE _ _ _ q1) :); have q48 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q33
       (Cash.Proof.hmul _ _ _ _ _ q37 q41 q47) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q96 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q48 q83 q95 :); have q130 := (Cash.Proof.hmul _ _ _ _ _ q7 q33 (Cash.Proof.mulL _ _ _ _ _ _ q122 q127 q129) :);
       have q131 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q115 q118) q130 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.right0 ℝ _ q125 q35 _ _ _ (@Cash.Proof.aj ℝ _ _ q125)
       (@Cash.Proof.aj ℝ _ _ q35)) (@Cash.Proof.aj ℝ _ _ _)) :); have q140 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q96 q131 q139 :); have q141 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q28 q140
       (@Cash.Proof.both ℝ _ _ _ q59 q125 _ _ _ q57 (@Cash.Proof.cLeaf ℝ _ q25 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q141 :)
     exact Classical.byContradiction q142)

end OAI.NumberTheory.RankCircuits.PF
