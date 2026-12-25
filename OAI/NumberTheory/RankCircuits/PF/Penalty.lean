-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.PF.Value

/-! Quadratic catalyst. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Filter Topology

structure Penalty (E : Type*) where
  s : Finset E
  w : E → ℝ
  pos : ∀ i, 0 < w i
  δ : ℝ
  small : 0 < δ

namespace Penalty

variable {E : Type*} (p : Penalty E)

/-- Feasible. -/
structure Ok (z : Stock E) : Prop where
  on : On p.s z
  lo : 0 ≤ z
  hi : ∀ i, z i ≤ 2*p.δ

def cost (z : Stock E) :=
  ∑ i ∈ p.s, p.w i / p.δ * (z i - p.δ)^2

def price (z : Stock E) (i : E) :=
  2 * (p.w i / p.δ) * (z i - p.δ)

variable {z x : Stock E}

lemma bound (h : p.Ok z) (i : E) : |p.price z i| ≤ 2 * p.w i := by
  have : 0 ≤ z i := h.lo i
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := p.w i
   let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q6 := DFunLike.coe z i
   let q7 := 2 * (q3 / p.δ) * (q6 - p.δ)
   let q8 := |q7|
   let q9 := p.δ⁻¹
   let q10 := Cash.Proof.pre q9 1 Cash.Proof.eps
   have q11 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q10)
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
   have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 q9) q12
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 (Cash.Proof.pre q3 1 q10)) (@Eq.refl Bool true)
   have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (Eq.trans (@Cash.Rules.div_rule ℝ q5 q3 p.δ) q13) q14
   have q16 := Cash.Proof.preR p.δ _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q10)
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q16) (@Eq.refl Bool true)
   have q18 := Cash.Proof.preR q6 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q10)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q18) (@Eq.refl Bool true)
   let q20 := Cash.Proof.pre p.δ 1 q10
   let q21 := Cash.Proof.pre q3 1 q20
   let q22 := Cash.Proof.leaf ⟨0, 2, 0⟩ q21
   let q23 := Cash.Proof.pre q3 1 (Cash.Proof.pre q6 1 q10)
   let q24 := Cash.Proof.leaf ⟨2, 0, 0⟩ q23
   have q25 := Cash.Proof.mulR _ _ _ _ _ _ q17 q19 (@Cash.Proof.aj ℝ q5 q22 q24)
   let q26 := Cash.Proof.pre p.δ 1 Cash.Proof.eps
   have q27 := @Cash.Proof.cLeaf ℝ q5 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 p.δ) q27
   have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q6) q28 (@Cash.Proof.ajs ℝ _ _ _)
   let q30 := |q7|
   let q31 := Cash.Proof.pre q30 1 Cash.Proof.eps
   have q32 := @Cash.Proof.cLeaf ℝ q5 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q30) q32
   let q34 := Cash.Proof.leaf ⟨0, 1, 0⟩ q31
   let q35 := Cash.Proof.node q22 q34
   have q36 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q22 q34) (@Cash.Proof.aj ℝ q5 q35 q24)
   have q37 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q15 q29 q25) q33 q36
   have q39 := fun (q4 : q8 = q7) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q37 q4
   have q41 := @Cash.Proof.cLeaf ℝ q5 q21 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q42 := @Cash.Proof.cLeaf ℝ q5 q23 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   let q43 := Cash.Proof.leaf ⟨2, 0, 0⟩ q21
   let q44 := Cash.Proof.leaf ⟨0, 2, 0⟩ q23
   have q45 := @Cash.Proof.both ℝ _ q22 q24 q43 q44 Cash.Proof.z Cash.Proof.z Cash.Proof.z q41 q42 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q46 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q15 q29 q25) q45
   have q47 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q43 q34) q44
   have q48 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q43 q34) q47
   have q50 := fun (q40 : q8 = -q7) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q46 q33 q48) q40
   have q51 := And.right (And.right (@Cash.Rules.abs_rule ℝ q5 q7))
   let q54 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
   have q55 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q28 (@Cash.Proof.azl ℝ q5 q54)
   have q57 := fun (q53 : p.δ = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q55 q53
   have q59 := @Cash.Proof.cLeaf ℝ q5 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := Cash.Proof.preL p.δ _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q10)
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
   have q62 := @Cash.Proof.normMul ℝ _ p.δ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) (@Cash.Proof.normAtom ℝ q5 p.δ) (@Cash.Proof.normAtom ℝ q5 q9) q61
   have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q62 q59) (@Cash.Proof.aj ℝ _ _ _)
   have q65 := fun (q58 : p.δ * q9 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q63 q58
   have q66 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 p.δ))
   have q68 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q69 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26)
   have q70 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 p.δ) q68 q69
   have q71 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q70 (@small E p)
   have q72 := @Cash.Proof.cLeaf ℝ q5 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q74 := fun (q67 : Cash.Proof.Holds Cash.Proof.Kind.eq q54) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q67 q71 q72)
   have q75 := Or.resolve_left (Or.imp q57 q65 (And.right (And.right q66))) q74
   let q76 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q76) rfl
   have q78 := @Cash.Proof.preR ℝ _ q3 q20 Cash.Proof.eps q20 1 (@Cash.Proof.epsR ℝ q5 q20)
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q78 (@Eq.refl Bool true)
   let q80 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
   have q81 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q76) q80
   have q82 := Cash.Proof.heqMul _ _ _ q75 (Cash.Proof.mulL _ _ _ _ _ _ q77 q79 q81)
   have q83 := @Cash.Proof.cLeaf ℝ q5 q76 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q84 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q76) rfl
   have q85 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 q3) q84
   let q86 := Cash.Proof.leaf ⟨1, 0, 0⟩ q31
   have q87 := @Cash.Proof.aj ℝ q5 q86 (Cash.Proof.leaf ⟨0, 2, 0⟩ q76)
   have q88 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q30) (Cash.Proof.normNeg _ _ _ q85 q83) q87
   have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q31) (@Eq.refl Bool true)
   have q91 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q76) rfl
   let q92 := Cash.Proof.leaf ⟨1, 0, 1⟩ q31
   have q93 := @Cash.Proof.aj ℝ q5 q92 (Cash.Proof.leaf ⟨0, 1, 0⟩ q76)
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q26) rfl
   have q97 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 p.δ) q96
   let q98 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q99 := @Cash.Proof.cLeaf ℝ q5 q98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q100 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q6) q99
   have q101 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ q26) (Cash.Proof.leaf ⟨0, 1, 0⟩ q98)
   have q102 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q97 q100 q101) (Ok.hi h i)
   have q103 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q26) rfl
   have q104 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q98) rfl
   have q105 := Cash.Proof.mulL _ _ _ _ _ _ q103 q104 (@Cash.Proof.aj ℝ _ _ _)
   have q106 := Cash.Proof.hmul _ _ _ _ _ q102 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q105
   have q109 := fun (q107 : 0 < q9) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q9 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q9) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5)
     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q107
   have q112 := fun (q110 : p.δ ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q55 q110
   have q115 := fun (q113 : Cash.Proof.Holds Cash.Proof.Kind.ge q54) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q113 q71 q72)
   have q116 := Or.resolve_right (Or.imp q109 q112 (And.left q66)) q115
   have q117 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q68 (@Cash.Proof.azr ℝ _ _)) (@pos E p i)
   have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q3 _ _ _ 1 q60) rfl
   have q119 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q10)
   have q120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (Cash.Proof.preR q3 _ _ _ 1 q119) (@Eq.refl Bool true)
   let q121 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
   have q122 := @Cash.Proof.aj ℝ q5 q121 (Cash.Proof.leaf ⟨0, 1, 1⟩ q23)
   have q123 := Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q106 (Cash.Proof.hmul _ _ _ _ _ q117 q116 q12) (Cash.Proof.mulL _ _ _ _ _ _ q118 q120 q122)
   have q124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q21) (@Eq.refl Bool true)
   have q125 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q23) (@Eq.refl Bool true)
   let q126 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
   have q127 := Cash.Proof.mulL _ _ _ _ _ _ q124 q125 (@Cash.Proof.aj ℝ q5 q43 q126)
   have q128 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q123 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q127
   have q129 := @Cash.Proof.aLeaf ℝ q5 q21 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
   let q130 := Cash.Proof.node q121 q92
   have q131 := @Cash.Proof.left0 ℝ _ q80 q92 q43 q121 q130 q129 (@Cash.Proof.aj ℝ q5 q121 q92)
   have q132 := Cash.Proof.right0 _ _ _ _ _ q131 (@Cash.Proof.aj ℝ q5 q130 q126)
   have q134 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q23) rfl
   have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q31) rfl
   let q136 := Cash.Proof.node q43 q86
   have q137 := @Cash.Proof.mulL ℝ _ q121 q92 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q43 q86 q136 q124 q135 (@Cash.Proof.aj ℝ q5 q43 q86)
   have q138 := Cash.Proof.mulL _ _ _ _ _ _ q137 q134 (@Cash.Proof.aj ℝ q5 q136 q44)
   have q140 := @Cash.Proof.cLeaf ℝ q5 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q141 := Cash.Proof.both _ _ _ _ _ _ _ q41 q140 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q142 := Cash.Proof.both _ _ _ _ _ _ _ q141 q42 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q146 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q5 q21) rfl
   have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q76) rfl
   have q148 := @Cash.Proof.aj ℝ q5 q22 (Cash.Proof.leaf ⟨2, 0, 0⟩ q76)
   have q149 := Cash.Proof.heqMul _ _ _ q82 (Cash.Proof.mulL _ _ _ _ _ _ q146 q147 q148)
   have q150 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q22 q86) q83 (@Cash.Proof.azr ℝ q5 (Cash.Proof.node q22 q86))
   have q151 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q6) q68 (@Cash.Proof.azr ℝ _ _)) this
   have q152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q3 _ _ _ 1 q119) rfl
   have q153 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q151 (Cash.Proof.hmul _ _ _ _ _ q117 q116 q12) q152
   have q154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q23) rfl
   have q155 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.ge Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q23) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q24 q153 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q154
   have q158 := fun (q1 : ¬|price p z i| ≤ 2 * q3) => have q89 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q88 (Cash.Proof.negLE _ _ _ q1) :); have q94 := (Cash.Proof.hmul _ _ _ _ _ q89 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q90 q91 q93) :); have q95 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q82 q94 (@Cash.Proof.both ℝ _ q80 _ q92 _ _ _ _ (@Cash.Proof.aj ℝ _ q80 q92) (@Cash.Proof.cLeaf ℝ _ q76 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azr ℝ _ _)) :); have q133 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q95 q128 q132 :); have q139 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q133 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q138 :);
     have q144 := (fun (q52 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q35 q24)) => have q143 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q52 q139 q142 :); (Cash.Proof.hfalse q143 :) :); have q145 := (Or.resolve_left
     (Or.imp q39 q50 (And.right q51)) q144 :); have q156 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hadd _ _ _ _ _ q149 q89 q150) q155 (@Cash.Proof.aj ℝ _ _ q24) :);
     have q157 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q145 q156 (@Cash.Proof.both ℝ _ _ q44 _ q24 _ _ _ (@Cash.Proof.both ℝ _ q43 q34 q22 q86 _ _ _ (@Cash.Proof.cLeaf ℝ _ q21 _ _ (@Eq.refl Bool true)) q140
     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q23 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q157 :)
   exact Classical.byContradiction q158)

lemma mix_ok (hx : p.Ok x) (hz : p.Ok z) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    p.Ok (t • x + (1-t) • z) := by
  refine ⟨(hx.on.smul _).add (hz.on.smul _),
    add_nonneg (smul_nonneg h0 hx.lo) (smul_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                                                        have q4 := fun (q1 : ¬0 ≤ 1 - t) => have q2 : ((1 - t) : ℝ) < 0 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination h1 + q2 : (0 : ℝ) < 0) :)
                                                        exact Classical.byContradiction q4)) hz.lo), fun i => ?_⟩
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q7 := fun (q1 : ¬t * DFunLike.coe x i + (1 - t) * DFunLike.coe z i ≤ 2 * p.δ) => have q3 : ((DFunLike.coe z i) : ℝ) ≤ (2 * p.δ) := ((Ok.hi hz i) :);
     have q4 : ((2 * p.δ) : ℝ) < (t * DFunLike.coe x i + (1 - t) * DFunLike.coe z i) := ((not_le.mp q1) :); have q5 : ((DFunLike.coe x i) : ℝ) ≤ (2 * p.δ) := ((Ok.hi hx i) :);
     (lt_irrefl _ (by linear_combination (1 / 2) * (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr q3)) + (1 / 2) * q4 + (1 / 2) * (mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr q5)) : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q7)


set_option maxHeartbeats 4000000 in
lemma convex {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (x z : Stock E) :
    p.cost (t • x + (1-t) • z) ≤ t * p.cost x + (1-t) * p.cost z := by
  unfold cost
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  have h : 0 ≤ (p.w i / p.δ) * t * (1-t) * (x i - z i)^2 := by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := p.w i
     let q3 := DFunLike.coe x i
     let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q5 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
       (@pos E p i)
     let q7 := p.δ⁻¹
     have q9 := fun (q6 : 0 < q7) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q7 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q7) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
       (@Cash.Proof.azr ℝ _ _)) q6
     let q11 := Cash.Proof.pre p.δ 1 Cash.Proof.eps
     have q12 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 p.δ) q12
     have q14 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
     have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q13 q14
     have q17 := fun (q10 : p.δ ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 q10
     have q18 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 p.δ))
     have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q21 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
     have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 p.δ) q20 q21
     have q23 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q22 (@small E p)
     have q24 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q26 := fun (q19 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q19 q23 q24)
     have q27 := Or.resolve_right (Or.imp q9 q17 (And.left q18)) q26
     have q28 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q7 1 Cash.Proof.eps)
     have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q28) rfl
     let q30 := Cash.Proof.pre t 1 Cash.Proof.eps
     have q31 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q30)
     have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 t) q20 q31
     have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 h0
     have q34 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q30)
     have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q34) rfl
     have q36 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q5 q27 q29) q33 q35
     have q37 := @Cash.Proof.cLeaf ℝ q4 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 t) q37
     have q39 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q30)
     have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q38 q39
     have q41 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q40 h1
     have q42 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
     have q43 := Cash.Proof.preL q2 _ _ _ 1 (Cash.Proof.preL q7 _ _ _ 1 q42)
     have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q43 rfl
     let q45 := Cash.Proof.pre q2 1 (Cash.Proof.pre q7 1 q30)
     have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q45) (@Eq.refl Bool true)
     have q47 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q45) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q7 1 (Cash.Proof.pre t 2 Cash.Proof.eps))))
     have q48 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q36 q41 (Cash.Proof.mulR _ _ _ _ _ _ q46 q44 q47)
     have q49 := Cash.Proof.preB (DFunLike.coe z i) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
     have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
     let q51 := Cash.Proof.pre (DFunLike.coe z i) 1 Cash.Proof.eps
     have q52 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q51)
     have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q52 rfl
     let q54 := Cash.Proof.pre (DFunLike.coe z i) 2 Cash.Proof.eps
     let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ q54
     let q56 := Cash.Proof.pre q3 1 q51
     let q57 := Cash.Proof.leaf ⟨0, 1, 0⟩ q56
     have q58 := Cash.Proof.mulR _ _ _ _ _ _ q50 q53 (@Cash.Proof.aj ℝ q4 q55 q57)
     have q59 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q51)
     have q60 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q59 rfl
     have q61 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
     have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q61 rfl
     let q63 := Cash.Proof.pre q3 2 Cash.Proof.eps
     let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q63
     have q65 := Cash.Proof.mulR _ _ _ _ _ _ q60 q62 (@Cash.Proof.ajs ℝ q4 q57 q64)
     have q66 := @Cash.Proof.aLeaf ℝ q4 q56 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     have q67 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q55 q64) (Cash.Proof.leaf ⟨0, 2, 0⟩ q56)
     have q68 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q55 q64) q66 q67
     have q69 := Cash.Proof.hsq _ _ (Cash.Proof.mulL _ _ _ _ _ _ q58 q65 q68)
     have q70 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q54)
     have q71 := Cash.Proof.preL q2 _ _ _ 1 (Cash.Proof.preL q7 _ _ _ 1 q70)
     have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 rfl
     have q73 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q63)
     have q74 := Cash.Proof.preL q2 _ _ _ 1 (Cash.Proof.preL q7 _ _ _ 1 q73)
     have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
     have q76 := Cash.Proof.mulR _ _ _ _ _ _ q72 q75 (@Cash.Proof.ajs ℝ _ _ _)
     have q77 := @Cash.Proof.preL ℝ _ t Cash.Proof.eps q56 q56 1 (@Cash.Proof.epsL ℝ q4 q56)
     let q78 := Cash.Proof.pre t 1 q56
     have q79 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.preL ℝ _ q7 q30 q56 q78 1 q77)
     have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q79 rfl
     have q81 := Cash.Proof.mulR _ _ _ _ _ _ q76 q80 (@Cash.Proof.aj ℝ _ _ _)
     have q82 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q2 _ q54 _ 1 (@Cash.Proof.preL ℝ _ q7 _ q54 _ 1 (@Cash.Proof.preL ℝ _ t _ q54 q54 2 (@Cash.Proof.epsL ℝ q4 q54)))) rfl
     have q83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q2 _ q63 _ 1 (@Cash.Proof.preL ℝ _ q7 _ q63 _ 1 (@Cash.Proof.preL ℝ _ t _ q63 q63 2 (@Cash.Proof.epsL ℝ q4 q63)))) rfl
     have q84 := Cash.Proof.mulR _ _ _ _ _ _ q82 q83 (@Cash.Proof.aj ℝ _ _ _)
     have q85 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.preL ℝ _ q2 _ q56 _ 1 (@Cash.Proof.preL ℝ _ q7 _ q56 _ 1 (@Cash.Proof.preL ℝ _ t _ q56 q56 2 (@Cash.Proof.epsL ℝ q4 q56)))) rfl
     have q86 := Cash.Proof.mulR _ _ _ _ _ _ q84 q85 (@Cash.Proof.ajs ℝ _ _ _)
     have q87 := Cash.Proof.mulL _ _ _ _ _ _ q81 q86 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
       (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q88 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q48 q69 q87
     have q89 := Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ q2 _) (@Cash.Proof.normMul ℝ _ q2 q7 _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ _ q7) q29)) (@Cash.Proof.normAtom ℝ q4 t) q35
     have q90 := Cash.Proof.normMul _ _ _ _ _ q89 q40 (Cash.Proof.mulR _ _ _ _ _ _ q46 q44 q47)
     have q91 := @Cash.Proof.cLeaf ℝ q4 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q92 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (DFunLike.coe z i)) q91
     let q93 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)
     let q94 := Cash.Proof.leaf ⟨0, 1, 0⟩ q51
     have q95 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q92 (@Cash.Proof.ajs ℝ q4 q93 q94)
     have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q49 rfl
     have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q52 rfl
     have q98 := @Cash.Proof.mulR ℝ _ q94 q93 q94 q55 q57 (Cash.Proof.node q55 q57) q96 q97 (@Cash.Proof.aj ℝ q4 q55 q57)
     have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q59 rfl
     have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
     have q101 := @Cash.Proof.mulR ℝ _ q94 q93 q93 q57 q64 (Cash.Proof.node q64 q57) q99 q100 (@Cash.Proof.ajs ℝ q4 q57 q64)
     have q102 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q95) (Cash.Proof.mulL _ _ _ _ _ _ q98 q101 q68)
     have q103 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 (Cash.Proof.pre q7 1 (Cash.Proof.pre t 1 q63))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q104 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 (Cash.Proof.pre q7 1 (Cash.Proof.pre t 2 q56))) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q105 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 (Cash.Proof.pre q7 1 (Cash.Proof.pre t 1 q54))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q106 := Cash.Proof.both _ _ _ _ _ _ _ q104 q105 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q107 := Cash.Proof.both _ _ _ _ _ _ _ q103 q106 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q108 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 (Cash.Proof.pre q7 1 (Cash.Proof.pre t 2 q54))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q109 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 (Cash.Proof.pre q7 1 q78)) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q110 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 (Cash.Proof.pre q7 1 (Cash.Proof.pre t 2 q63))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q111 := Cash.Proof.both _ _ _ _ _ _ _ q109 q110 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q112 := Cash.Proof.both _ _ _ _ _ _ _ q108 q111 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q113 := Cash.Proof.both _ _ _ _ _ _ _ q107 q112 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q114 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q90 q102 q87) q113
     have q115 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q114 (@Cash.Proof.azl ℝ _ _)
     have q118 := fun (q1 : ¬0 ≤ q2 / p.δ * t * (1 - t) * (q3 - DFunLike.coe z i) ^ 2) => have q116 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q115 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q117 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q88 q116 q113 :); (Cash.Proof.hfalse q117 :)
     exact Classical.byContradiction q118)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := p.w i
   let q3 := q2 / p.δ
   let q4 := (t * DFunLike.coe x i + (1 - t) * DFunLike.coe z i - p.δ) ^ 2
   let q5 := DFunLike.coe x i
   let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q7 := p.δ⁻¹
   let q8 := Cash.Proof.pre q7 1 Cash.Proof.eps
   have q9 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q8)
   have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
   have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 q7) q10
   let q12 := Cash.Proof.pre q2 1 q8
   have q13 := Cash.Proof.preR t _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q12)
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 (@Eq.refl Bool true)
   have q15 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 q2 p.δ) q11) (@Cash.Proof.normAtom ℝ q6 t) q14
   have q16 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 t) q16
   have q18 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
   have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) q17 q18
   let q20 := Cash.Proof.pre t 1 q12
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q20) (@Eq.refl Bool true)
   have q22 := Cash.Proof.preB t _ _ _ 1 1 (@Cash.Proof.epsR ℝ q6 q12)
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q22 rfl
   have q24 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 2 q12))
   have q25 := Cash.Proof.normMul _ _ _ _ _ q15 q19 (Cash.Proof.mulR _ _ _ _ _ _ q21 q23 q24)
   let q26 := Cash.Proof.pre (DFunLike.coe z i) 1 Cash.Proof.eps
   have q27 := @Cash.Proof.cLeaf ℝ q6 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (DFunLike.coe z i)) q27
   let q29 := Cash.Proof.pre q5 1 Cash.Proof.eps
   let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
   have q31 := @Cash.Proof.ajs ℝ q6 q30 (Cash.Proof.leaf ⟨0, 1, 0⟩ q26)
   have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q5) q28 q31
   have q33 := Cash.Proof.preB (DFunLike.coe z i) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q33 rfl
   have q35 := Cash.Proof.preR q5 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q26)
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q35 rfl
   let q37 := Cash.Proof.pre (DFunLike.coe z i) 2 Cash.Proof.eps
   let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
   let q39 := Cash.Proof.pre q5 1 q26
   let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
   have q41 := Cash.Proof.mulR _ _ _ _ _ _ q34 q36 (@Cash.Proof.aj ℝ q6 q38 q40)
   have q42 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q26)
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q42 rfl
   have q44 := Cash.Proof.preB q5 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
   let q46 := Cash.Proof.pre q5 2 Cash.Proof.eps
   let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
   have q48 := Cash.Proof.mulR _ _ _ _ _ _ q43 q45 (@Cash.Proof.ajs ℝ q6 q40 q47)
   have q49 := @Cash.Proof.aLeaf ℝ q6 q39 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q50 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q38 q47) (Cash.Proof.leaf ⟨0, 2, 0⟩ q39)
   have q51 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q38 q47) q49 q50
   have q52 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q32) (Cash.Proof.mulL _ _ _ _ _ _ q41 q48 q51)
   have q53 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q37)
   have q54 := Cash.Proof.preL t _ _ _ 1 (Cash.Proof.preL q2 _ _ _ 1 q53)
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
   have q56 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q46)
   have q57 := Cash.Proof.preL t _ _ _ 1 (Cash.Proof.preL q2 _ _ _ 1 q56)
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
   have q59 := Cash.Proof.mulR _ _ _ _ _ _ q55 q58 (@Cash.Proof.aj ℝ _ _ _)
   have q60 := @Cash.Proof.preL ℝ _ q7 Cash.Proof.eps q39 q39 1 (@Cash.Proof.epsL ℝ q6 q39)
   let q61 := Cash.Proof.pre q7 1 q39
   have q62 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.preL ℝ _ q2 q8 q39 q61 1 q60)
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q62 rfl
   have q64 := Cash.Proof.mulR _ _ _ _ _ _ q59 q63 (@Cash.Proof.aj ℝ _ _ _)
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ t q12 q37 _ 2 (Cash.Proof.preL q2 _ _ _ 1 q53)) rfl
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ t q12 q46 _ 2 (Cash.Proof.preL q2 _ _ _ 1 q56)) rfl
   let q67 := Cash.Proof.pre q2 1 (Cash.Proof.pre q7 1 q37)
   let q68 := Cash.Proof.pre t 2 q67
   let q69 := Cash.Proof.leaf ⟨0, 1, 0⟩ q68
   let q70 := Cash.Proof.pre q2 1 (Cash.Proof.pre q7 1 q46)
   let q71 := Cash.Proof.pre t 2 q70
   let q72 := Cash.Proof.leaf ⟨0, 1, 0⟩ q71
   have q73 := Cash.Proof.mulR _ _ _ _ _ _ q65 q66 (@Cash.Proof.ajs ℝ q6 q69 q72)
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.preL ℝ _ t q12 q39 _ 2 (@Cash.Proof.preL ℝ _ q2 q8 q39 q61 1 q60)) rfl
   let q75 := Cash.Proof.pre q2 1 q61
   let q76 := Cash.Proof.pre t 2 q75
   let q77 := Cash.Proof.leaf ⟨2, 0, 0⟩ q76
   have q78 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.node q72 q69) q77
   have q79 := Cash.Proof.mulL _ _ _ _ _ _ q64 (Cash.Proof.mulR _ _ _ _ _ _ q73 q74 q78) (@Cash.Proof.both ℝ _ _ _ q77 _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ q77 _ _ (@Cash.Proof.aj ℝ _ _ q77) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.right0 ℝ _ q72 q69 _ _ _ (@Cash.Proof.ajs ℝ _ _ q72) (@Cash.Proof.aj ℝ _ _ q69)) (@Cash.Proof.aj ℝ _ _ _))
   have q80 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q81 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q25 q52 q79) q80 (@Cash.Proof.azr ℝ _ _)
   have q82 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q81 h
   let q83 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q84 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q83)
   have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q84) (@Eq.refl Bool true)
   have q86 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 q2 p.δ) q11) (@Cash.Proof.normAtom ℝ q6 q4) q85
   have q87 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre p.δ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q88 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 p.δ) q87
   let q89 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre p.δ 1 Cash.Proof.eps)
   have q90 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q5) q88 (@Cash.Proof.ajs ℝ q6 q30 q89)
   have q91 := Cash.Proof.preB p.δ _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q91 rfl
   have q93 := Cash.Proof.preL p.δ _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q29)
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q93 rfl
   let q95 := Cash.Proof.pre p.δ 2 Cash.Proof.eps
   let q96 := Cash.Proof.leaf ⟨1, 0, 0⟩ q95
   let q97 := Cash.Proof.pre p.δ 1 q29
   let q98 := Cash.Proof.leaf ⟨0, 1, 0⟩ q97
   have q99 := Cash.Proof.mulR _ _ _ _ _ _ q92 q94 (@Cash.Proof.aj ℝ q6 q96 q98)
   have q100 := Cash.Proof.preR p.δ _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q29)
   have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q100 rfl
   have q102 := @Cash.Proof.mulR ℝ _ q89 q30 q30 q98 q47 (Cash.Proof.node q47 q98) q101 q45 (@Cash.Proof.ajs ℝ q6 q98 q47)
   have q103 := @Cash.Proof.aLeaf ℝ q6 q97 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q104 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q96 q47) (Cash.Proof.leaf ⟨0, 2, 0⟩ q97)
   have q105 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q96 q47) q103 q104
   have q106 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q90) (Cash.Proof.mulL _ _ _ _ _ _ q99 q102 q105)
   have q107 := Cash.Proof.preR p.δ _ _ _ 2 (@Cash.Proof.epsR ℝ q6 q8)
   have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q107) (@Eq.refl Bool true)
   have q109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q56) rfl
   let q110 := Cash.Proof.pre q2 1 (Cash.Proof.pre p.δ 2 q8)
   let q111 := Cash.Proof.leaf ⟨1, 0, 0⟩ q110
   have q112 := @Cash.Proof.aj ℝ q6 q111 (Cash.Proof.leaf ⟨1, 0, 0⟩ q70)
   have q113 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q29)
   have q114 := Cash.Proof.preL q2 _ _ _ 1 (Cash.Proof.preR p.δ _ _ _ 1 q113)
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q114 (@Eq.refl Bool true)
   have q116 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q108 q109 q112) q115 (@Cash.Proof.ajs ℝ _ _ _)
   have q117 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 q2 p.δ) q11) q106 q116
   have q118 := @Cash.Proof.preL ℝ _ t Cash.Proof.eps q110 q110 1 (@Cash.Proof.epsL ℝ q6 q110)
   have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q118 (@Eq.refl Bool true)
   have q120 := @Cash.Proof.preL ℝ _ t Cash.Proof.eps q70 q70 1 (@Cash.Proof.epsL ℝ q6 q70)
   have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q120 (@Eq.refl Bool true)
   let q122 := Cash.Proof.pre t 1 q110
   let q123 := Cash.Proof.leaf ⟨1, 0, 0⟩ q122
   let q124 := Cash.Proof.pre t 1 q70
   let q125 := Cash.Proof.leaf ⟨1, 0, 0⟩ q124
   have q126 := Cash.Proof.mulR _ _ _ _ _ _ q119 q121 (@Cash.Proof.aj ℝ q6 q123 q125)
   let q127 := Cash.Proof.pre q2 1 (Cash.Proof.pre p.δ 1 (Cash.Proof.pre q7 1 q29))
   have q128 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q127)
   have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q128 (@Eq.refl Bool true)
   let q130 := Cash.Proof.pre t 1 q127
   let q131 := Cash.Proof.leaf ⟨0, 2, 0⟩ q130
   have q132 := @Cash.Proof.ajs ℝ q6 q131 (Cash.Proof.node q123 q125)
   have q133 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 t) q117 (Cash.Proof.mulR _ _ _ _ _ _ q129 q126 q132)
   have q134 := Cash.Proof.preL p.δ _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q26)
   have q135 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q134 rfl
   let q136 := Cash.Proof.pre p.δ 1 q26
   let q137 := Cash.Proof.leaf ⟨0, 1, 0⟩ q136
   have q138 := Cash.Proof.mulR _ _ _ _ _ _ q92 q135 (@Cash.Proof.aj ℝ q6 q96 q137)
   have q139 := Cash.Proof.preR p.δ _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q26)
   have q140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q139 rfl
   have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
   let q142 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
   have q143 := @Cash.Proof.mulR ℝ _ q89 q142 q142 q137 q38 (Cash.Proof.node q38 q137) q140 q141 (@Cash.Proof.ajs ℝ q6 q137 q38)
   have q144 := @Cash.Proof.aLeaf ℝ q6 q136 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q145 := Cash.Proof.leaf ⟨0, 2, 0⟩ q136
   have q146 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q96 q38) q145
   have q147 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q96 q38) q144 q146
   have q148 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q89 _ (@Cash.Proof.normAtom ℝ q6 (DFunLike.coe z i)) q88 (@Cash.Proof.ajs ℝ _ _ q89))) (Cash.Proof.mulL _ _ _ _ _ _ q138 q143 q147)
   have q149 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q26)
   have q150 := Cash.Proof.preL q2 _ _ _ 1 (Cash.Proof.preR p.δ _ _ _ 1 q149)
   have q151 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q150 (@Eq.refl Bool true)
   have q152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q53) rfl
   let q153 := Cash.Proof.leaf ⟨1, 0, 0⟩ q67
   have q154 := Cash.Proof.mulR _ _ _ _ _ _ q108 q152 (@Cash.Proof.ajs ℝ q6 q111 q153)
   let q155 := Cash.Proof.node q153 q111
   let q156 := Cash.Proof.pre q2 1 (Cash.Proof.pre p.δ 1 (Cash.Proof.pre q7 1 q26))
   let q157 := Cash.Proof.leaf ⟨0, 2, 0⟩ q156
   have q158 := Cash.Proof.mulR _ _ _ _ _ _ q154 q151 (@Cash.Proof.aj ℝ q6 q155 q157)
   have q159 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 q2 p.δ) q11) q148 q158
   have q160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q67) (@Eq.refl Bool true)
   have q161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q110) rfl
   have q162 := @Cash.Proof.mulR ℝ _ q153 q111 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q153 q111 q155 q160 q161 (@Cash.Proof.aj ℝ q6 q153 q111)
   have q163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q6 q156) (@Eq.refl Bool true)
   have q164 := @Cash.Proof.mulR ℝ _ q155 q157 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q155 q157 (Cash.Proof.node q155 q157) q162 q163 (@Cash.Proof.aj ℝ q6 q155 q157)
   have q165 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q118 rfl
   have q166 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q67)
   have q167 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q166 rfl
   let q168 := Cash.Proof.pre t 1 q67
   let q169 := Cash.Proof.leaf ⟨0, 1, 0⟩ q168
   let q170 := Cash.Proof.leaf ⟨0, 1, 0⟩ q122
   have q171 := Cash.Proof.mulR _ _ _ _ _ _ q167 q165 (@Cash.Proof.aj ℝ q6 q169 q170)
   have q172 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q156)
   have q173 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) q172 rfl
   let q174 := Cash.Proof.pre t 1 q156
   let q175 := Cash.Proof.leaf ⟨2, 0, 0⟩ q174
   have q176 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q169 q170) q175
   have q177 := Cash.Proof.mulL _ _ _ _ _ _ q164 (Cash.Proof.mulR _ _ _ _ _ _ q171 q173 q176) (@Cash.Proof.ajs ℝ _ _ _)
   have q178 := @Cash.Proof.cLeaf ℝ q6 q122 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q179 := @Cash.Proof.right1 ℝ _ q169 q170 q123 Cash.Proof.z q169 q178 (@Cash.Proof.azr ℝ q6 q169)
   let q180 := Cash.Proof.node q175 q125
   have q181 := Cash.Proof.both _ _ _ _ _ _ _ q179 (@Cash.Proof.ajs ℝ q6 q125 q175) (@Cash.Proof.aj ℝ q6 q169 q180)
   let q182 := Cash.Proof.node q157 q131
   have q183 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q131 q157) (@Cash.Proof.aj ℝ q6 q155 q182)
   have q184 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q169 q180) (Cash.Proof.node q155 q182)
   have q185 := Cash.Proof.normAdd _ _ _ _ _ q133 (Cash.Proof.normMul _ _ _ _ _ q19 q159 q177) (Cash.Proof.both _ _ _ _ _ _ _ q181 q183 q184)
   have q186 := @Cash.Proof.cLeaf ℝ q6 q168 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q187 := @Cash.Proof.cLeaf ℝ q6 q174 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q188 := @Cash.Proof.cLeaf ℝ q6 q124 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q189 := Cash.Proof.leaf ⟨0, 2, 0⟩ q174
   let q190 := Cash.Proof.leaf ⟨0, 1, 0⟩ q124
   have q191 := @Cash.Proof.both ℝ _ q175 q125 q189 q190 Cash.Proof.z Cash.Proof.z Cash.Proof.z q187 q188 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q192 := Cash.Proof.both _ _ _ _ _ _ _ q186 q191 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q193 := @Cash.Proof.cLeaf ℝ q6 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q194 := @Cash.Proof.cLeaf ℝ q6 q110 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q195 := Cash.Proof.leaf ⟨0, 1, 0⟩ q67
   let q196 := Cash.Proof.leaf ⟨0, 1, 0⟩ q110
   have q197 := @Cash.Proof.both ℝ _ q153 q111 q195 q196 Cash.Proof.z Cash.Proof.z Cash.Proof.z q193 q194 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q198 := @Cash.Proof.cLeaf ℝ q6 q156 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q199 := @Cash.Proof.cLeaf ℝ q6 q130 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q200 := Cash.Proof.leaf ⟨2, 0, 0⟩ q156
   let q201 := Cash.Proof.leaf ⟨2, 0, 0⟩ q130
   have q202 := @Cash.Proof.both ℝ _ q157 q131 q200 q201 Cash.Proof.z Cash.Proof.z Cash.Proof.z q198 q199 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q203 := Cash.Proof.both _ _ _ _ _ _ _ q197 q202 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q204 := Cash.Proof.both _ _ _ _ _ _ _ q192 q203 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q205 := Cash.Proof.normSub _ _ _ _ _ q86 (Cash.Proof.normNeg _ _ _ q185 q204) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q207 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q26) rfl
   have q208 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q26)
   have q209 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q208 rfl
   have q210 := Cash.Proof.mulL _ _ _ _ _ _ q207 q209 (@Cash.Proof.aj ℝ _ q142 _)
   have q211 := Cash.Proof.normMul _ _ _ _ _ q19 (@Cash.Proof.normAtom ℝ q6 (DFunLike.coe z i)) q210
   have q212 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q29)
   have q213 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q212 rfl
   have q214 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 t) (@Cash.Proof.normAtom ℝ q6 q5) q213
   let q215 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 q29)
   let q216 := Cash.Proof.node q142 q215
   let q217 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 q26)
   have q218 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q215 q142) (@Cash.Proof.aj ℝ q6 q216 q217)
   have q219 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q214 q211 q218) q88 (@Cash.Proof.left0 ℝ _ q216 q217 q89 _ _ (@Cash.Proof.ajs ℝ _ q216 q89) (@Cash.Proof.aj ℝ _ _ q217))
   have q220 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR t _ _ _ 1 q93) rfl
   let q221 := Cash.Proof.pre t 1 q97
   let q222 := Cash.Proof.leaf ⟨0, 1, 0⟩ q221
   have q223 := Cash.Proof.mulR _ _ _ _ _ _ q135 q220 (@Cash.Proof.ajs ℝ q6 q137 q222)
   let q224 := Cash.Proof.node q222 q137
   have q225 := Cash.Proof.mulR _ _ _ _ _ _ q92 q223 (@Cash.Proof.aj ℝ q6 q96 q224)
   have q226 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL t _ _ _ 1 q100) rfl
   have q227 := @Cash.Proof.mulL ℝ _ q142 q215 q89 q137 q222 q224 q140 q226 (@Cash.Proof.ajs ℝ q6 q137 q222)
   have q228 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR t _ _ _ 1 q35) rfl
   let q229 := Cash.Proof.pre t 1 q39
   let q230 := Cash.Proof.leaf ⟨1, 0, 0⟩ q229
   have q231 := Cash.Proof.mulR _ _ _ _ _ _ q141 q228 (@Cash.Proof.ajs ℝ q6 q38 q230)
   have q232 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q42) rfl
   have q233 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB t _ _ _ 1 1 q44) rfl
   let q234 := Cash.Proof.pre t 2 q46
   let q235 := Cash.Proof.leaf ⟨1, 0, 0⟩ q234
   have q236 := Cash.Proof.mulR _ _ _ _ _ _ q232 q233 (@Cash.Proof.aj ℝ q6 q230 q235)
   have q237 := @Cash.Proof.aLeaf ℝ q6 q229 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q238 := Cash.Proof.leaf ⟨2, 0, 0⟩ q229
   let q239 := Cash.Proof.node q38 q235
   have q240 := Cash.Proof.both _ _ _ _ _ _ _ q237 (@Cash.Proof.aj ℝ q6 q38 q235) (@Cash.Proof.aj ℝ q6 q238 q239)
   have q241 := @Cash.Proof.ajs ℝ q6 q224 (Cash.Proof.node q238 q239)
   have q242 := Cash.Proof.mulR _ _ _ _ _ _ q227 (Cash.Proof.mulL _ _ _ _ _ _ q231 q236 q240) q241
   let q243 := Cash.Proof.node q238 q96
   have q244 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q96 q238) (@Cash.Proof.aj ℝ q6 q243 q239)
   have q245 := @Cash.Proof.aLeaf ℝ q6 q221 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q246 := Cash.Proof.leaf ⟨0, 2, 0⟩ q221
   have q247 := Cash.Proof.both _ _ _ _ _ _ _ q245 q144 (@Cash.Proof.aj ℝ q6 q246 q145)
   let q248 := Cash.Proof.node q243 q239
   have q249 := @Cash.Proof.aj ℝ q6 q248 (Cash.Proof.node q246 q145)
   have q250 := Cash.Proof.mulL _ _ _ _ _ _ q225 q242 (Cash.Proof.both _ _ _ _ _ _ _ q244 q247 q249)
   have q251 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR t _ _ _ 1 q134) rfl
   have q252 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR t _ _ _ 1 q33) rfl
   have q253 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB t _ _ _ 1 1 q42) rfl
   let q254 := Cash.Proof.pre t 1 q37
   let q255 := Cash.Proof.leaf ⟨0, 1, 0⟩ q254
   let q256 := Cash.Proof.pre t 2 q39
   let q257 := Cash.Proof.leaf ⟨0, 1, 0⟩ q256
   have q258 := Cash.Proof.mulL _ _ _ _ _ _ q252 q253 (@Cash.Proof.aj ℝ q6 q255 q257)
   let q259 := Cash.Proof.pre t 1 q136
   let q260 := Cash.Proof.leaf ⟨1, 0, 0⟩ q259
   let q261 := Cash.Proof.node q255 q257
   have q262 := Cash.Proof.mulL _ _ _ _ _ _ q251 q258 (@Cash.Proof.aj ℝ q6 q260 q261)
   have q263 := Cash.Proof.mulR _ _ _ _ _ _ q250 q262 (@Cash.Proof.aj ℝ _ _ _)
   have q264 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q139) rfl
   have q265 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL t _ _ _ 1 q33) rfl
   have q266 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB t _ _ _ 1 1 q35) rfl
   have q267 := @Cash.Proof.mulR ℝ _ q142 q215 q217 q255 q257 q261 q265 q266 (@Cash.Proof.aj ℝ q6 q255 q257)
   have q268 := @Cash.Proof.mulR ℝ _ q89 q216 q217 q260 q261 (Cash.Proof.node q260 q261) q264 q267 (@Cash.Proof.aj ℝ q6 q260 q261)
   have q269 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB t _ _ _ 1 1 q33) rfl
   have q270 := Cash.Proof.mulR _ _ _ _ _ _ q268 q269 (@Cash.Proof.ajs ℝ _ _ _)
   let q271 := Cash.Proof.pre t 2 q37
   let q272 := Cash.Proof.leaf ⟨1, 0, 0⟩ q271
   let q273 := Cash.Proof.node q272 q246
   have q274 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q246 q272) (@Cash.Proof.aj ℝ q6 q273 q145)
   let q275 := Cash.Proof.node q273 q145
   have q276 := Cash.Proof.left1 _ _ _ _ _ q274 (@Cash.Proof.aj ℝ q6 q248 q275)
   have q277 := @Cash.Proof.aLeaf ℝ q6 q259 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q278 := @Cash.Proof.aLeaf ℝ q6 q254 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q279 := @Cash.Proof.aLeaf ℝ q6 q256 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q280 := Cash.Proof.leaf ⟨0, 2, 0⟩ q254
   let q281 := Cash.Proof.leaf ⟨0, 2, 0⟩ q256
   have q282 := Cash.Proof.both _ _ _ _ _ _ _ q278 q279 (@Cash.Proof.aj ℝ q6 q280 q281)
   let q283 := Cash.Proof.leaf ⟨2, 0, 0⟩ q259
   let q284 := Cash.Proof.node q280 q281
   have q285 := Cash.Proof.both _ _ _ _ _ _ _ q277 q282 (@Cash.Proof.aj ℝ q6 q283 q284)
   let q286 := Cash.Proof.node q248 q275
   have q287 := @Cash.Proof.aj ℝ q6 q286 (Cash.Proof.node q283 q284)
   have q288 := Cash.Proof.mulL _ _ _ _ _ _ q263 q270 (Cash.Proof.both _ _ _ _ _ _ _ q276 q285 q287)
   have q289 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q219) q288
   let q290 := Cash.Proof.leaf ⟨0, 1, 0⟩ q83
   let q291 := Cash.Proof.node q290 q280
   have q292 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q280 q290) (@Cash.Proof.aj ℝ q6 q291 q281)
   let q293 := Cash.Proof.node q291 q281
   have q294 := Cash.Proof.left1 _ _ _ _ _ q292 (@Cash.Proof.aj ℝ q6 q283 q293)
   have q295 := @Cash.Proof.aj ℝ q6 q286 (Cash.Proof.node q283 q293)
   have q296 := @Cash.Proof.cLeaf ℝ q6 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q297 := @Cash.Proof.normNeg ℝ _ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q83) q290 (@Cash.Proof.normAtom ℝ q6 q4) q296
   have q298 := Cash.Proof.normSub _ _ _ _ _ q289 q297 (Cash.Proof.left1 _ _ _ _ _ q294 q295)
   have q299 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q229) (@Eq.refl Bool true)
   have q300 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q95) rfl
   let q301 := Cash.Proof.leaf ⟨1, 0, 1⟩ q95
   let q302 := Cash.Proof.node q230 q301
   have q303 := @Cash.Proof.mulL ℝ _ q238 q96 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q230 q301 q302 q299 q300 (@Cash.Proof.aj ℝ q6 q230 q301)
   have q304 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q37) rfl
   have q305 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q234) rfl
   have q306 := Cash.Proof.mulL _ _ _ _ _ _ q304 q305 (@Cash.Proof.aj ℝ _ _ _)
   have q307 := @Cash.Proof.aj ℝ q6 q302 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q37) (Cash.Proof.leaf ⟨1, 0, 1⟩ q234))
   have q308 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q136) (@Eq.refl Bool true)
   have q309 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q271) rfl
   have q310 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q221) (@Eq.refl Bool true)
   let q311 := Cash.Proof.leaf ⟨1, 0, 1⟩ q271
   have q312 := Cash.Proof.mulL _ _ _ _ _ _ q309 q310 (@Cash.Proof.aj ℝ q6 q311 q222)
   have q313 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q311 q222) q137
   have q314 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q303 q306 q307) (Cash.Proof.mulL _ _ _ _ _ _ q312 q308 q313) (@Cash.Proof.aj ℝ _ _ _)
   have q315 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q259) (@Eq.refl Bool true)
   have q316 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q256) (@Eq.refl Bool true)
   have q317 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q83) (@Eq.refl Bool true)
   have q318 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q254) rfl
   let q319 := Cash.Proof.leaf ⟨0, 1, 1⟩ q83
   have q320 := Cash.Proof.mulL _ _ _ _ _ _ q317 q318 (@Cash.Proof.aj ℝ q6 q319 q255)
   let q321 := Cash.Proof.node q319 q255
   have q322 := Cash.Proof.mulL _ _ _ _ _ _ q320 q316 (@Cash.Proof.aj ℝ q6 q321 q257)
   have q323 := @Cash.Proof.aj ℝ q6 q260 (Cash.Proof.node q321 q257)
   have q324 := Cash.Proof.mulL _ _ _ _ _ _ q314 (Cash.Proof.mulL _ _ _ _ _ _ q315 q322 q323) (@Cash.Proof.aj ℝ _ _ _)
   have q325 := Cash.Proof.heqMul _ _ _ (Cash.Proof.aliasFact _ _ q298) q324
   have q326 := @Cash.Proof.preR ℝ _ q7 q39 Cash.Proof.eps q39 1 (@Cash.Proof.epsR ℝ q6 q39)
   have q327 := @Cash.Proof.preL ℝ _ t q39 q12 q75 1 (@Cash.Proof.preR ℝ _ q2 q39 q8 q61 1 q326)
   have q328 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q327 rfl
   have q329 := Cash.Proof.preL p.δ _ _ _ 2 (@Cash.Proof.epsL ℝ q6 q8)
   have q330 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preR q2 _ _ _ 1 q329) (@Eq.refl Bool true)
   let q331 := Cash.Proof.pre t 1 q75
   have q332 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q331) (Cash.Proof.leaf ⟨1, 0, 1⟩ q110)
   have q333 := Cash.Proof.preR q7 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q37)
   have q334 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preR q2 _ _ _ 1 q333) (@Eq.refl Bool true)
   have q335 := Cash.Proof.preR q7 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q46)
   have q336 := Cash.Proof.preL t _ _ _ 2 (Cash.Proof.preR q2 _ _ _ 1 q335)
   have q337 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q336 rfl
   have q338 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 1⟩ q67) (Cash.Proof.leaf ⟨1, 0, 1⟩ q71)
   have q339 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q328 q330 q332) (Cash.Proof.mulL _ _ _ _ _ _ q334 q337 q338) (@Cash.Proof.ajs ℝ _ _ _)
   have q340 := Cash.Proof.preL t _ _ _ 2 (Cash.Proof.preR q2 _ _ _ 1 q333)
   have q341 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q340 rfl
   have q342 := Cash.Proof.preR q7 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q29)
   have q343 := Cash.Proof.preR q2 _ _ _ 1 (Cash.Proof.preL p.δ _ _ _ 1 q342)
   have q344 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL t _ _ _ 1 q343) rfl
   have q345 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 1⟩ q68) (Cash.Proof.leaf ⟨0, 1, 0⟩ q130)
   have q346 := Cash.Proof.preR q7 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q26)
   have q347 := Cash.Proof.preR q2 _ _ _ 1 (Cash.Proof.preL p.δ _ _ _ 1 q346)
   have q348 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q347 (@Eq.refl Bool true)
   have q349 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q341 q344 q345) q348 (@Cash.Proof.ajs ℝ _ _ _)
   have q350 := Cash.Proof.mulL _ _ _ _ _ _ q339 q349 (@Cash.Proof.aj ℝ _ _ _)
   have q351 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q347) rfl
   have q352 := Cash.Proof.preL t _ _ _ 1 (Cash.Proof.preR q2 _ _ _ 1 q333)
   have q353 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q352 rfl
   have q354 := Cash.Proof.preR q7 _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q83)
   let q355 := Cash.Proof.pre q7 1 q83
   have q356 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.preR ℝ _ q2 q83 q8 q355 1 q354) (@Eq.refl Bool true)
   let q357 := Cash.Proof.pre q2 1 q355
   let q358 := Cash.Proof.leaf ⟨0, 1, 1⟩ q357
   have q359 := Cash.Proof.mulL _ _ _ _ _ _ q356 q353 (@Cash.Proof.aj ℝ q6 q358 q169)
   have q360 := Cash.Proof.preL t _ _ _ 2 (@Cash.Proof.preR ℝ _ q2 q39 q8 q61 1 q326)
   have q361 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q360 rfl
   let q362 := Cash.Proof.node q358 q169
   let q363 := Cash.Proof.leaf ⟨0, 1, 0⟩ q76
   have q364 := Cash.Proof.mulL _ _ _ _ _ _ q359 q361 (@Cash.Proof.aj ℝ q6 q362 q363)
   have q365 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q174) (Cash.Proof.node q362 q363)
   have q366 := Cash.Proof.mulL _ _ _ _ _ _ q350 (Cash.Proof.mulL _ _ _ _ _ _ q351 q364 q365) (@Cash.Proof.ajs ℝ _ _ _)
   have q367 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q76) (@Eq.refl Bool true)
   have q368 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q357) (@Eq.refl Bool true)
   have q369 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q168) (@Eq.refl Bool true)
   let q370 := Cash.Proof.leaf ⟨0, 1, 0⟩ q357
   let q371 := Cash.Proof.leaf ⟨0, 2, 0⟩ q168
   have q372 := Cash.Proof.mulL _ _ _ _ _ _ q368 q369 (@Cash.Proof.aj ℝ q6 q370 q371)
   let q373 := Cash.Proof.node q370 q371
   let q374 := Cash.Proof.leaf ⟨0, 2, 0⟩ q76
   have q375 := Cash.Proof.mulL _ _ _ _ _ _ q372 q367 (@Cash.Proof.aj ℝ q6 q373 q374)
   have q376 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q174) (@Eq.refl Bool true)
   have q377 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q373 q374) q175
   have q378 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q67) (@Eq.refl Bool true)
   have q379 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q71) (@Eq.refl Bool true)
   let q380 := Cash.Proof.leaf ⟨1, 0, 0⟩ q71
   have q381 := Cash.Proof.mulL _ _ _ _ _ _ q378 q379 (@Cash.Proof.aj ℝ q6 q153 q380)
   have q382 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q110) (@Eq.refl Bool true)
   have q383 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q331) (@Eq.refl Bool true)
   let q384 := Cash.Proof.leaf ⟨2, 0, 0⟩ q331
   have q385 := Cash.Proof.mulL _ _ _ _ _ _ q382 q383 (@Cash.Proof.aj ℝ q6 q111 q384)
   let q386 := Cash.Proof.node q153 q380
   let q387 := Cash.Proof.node q111 q384
   have q388 := Cash.Proof.mulL _ _ _ _ _ _ q381 q385 (@Cash.Proof.aj ℝ q6 q386 q387)
   have q389 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q156) (@Eq.refl Bool true)
   have q390 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q130) (@Eq.refl Bool true)
   have q391 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q68) (@Eq.refl Bool true)
   let q392 := Cash.Proof.leaf ⟨1, 0, 0⟩ q68
   have q393 := Cash.Proof.mulL _ _ _ _ _ _ q390 q391 (@Cash.Proof.aj ℝ q6 q131 q392)
   let q394 := Cash.Proof.node q131 q392
   have q395 := Cash.Proof.mulL _ _ _ _ _ _ q389 q393 (@Cash.Proof.aj ℝ q6 q157 q394)
   have q396 := Cash.Proof.mulL _ _ _ _ _ _ q388 q395 (@Cash.Proof.aj ℝ _ _ _)
   have q397 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q375 q376 q377) q396 (@Cash.Proof.aj ℝ _ _ _)
   have q398 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q325 q366) q397
   have q399 := @Cash.Proof.cLeaf ℝ q6 q174 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q400 := @Cash.Proof.left0 ℝ _ q189 q190 q175 Cash.Proof.z q190 q399 (@Cash.Proof.azl ℝ q6 q190)
   have q401 := @Cash.Proof.cLeaf ℝ q6 q357 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q402 := @Cash.Proof.aLeaf ℝ q6 q168 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   let q403 := Cash.Proof.leaf ⟨1, 0, 0⟩ q168
   have q404 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q357) q403 q370 q371 Cash.Proof.z q169 q169 q401 q402 (@Cash.Proof.azl ℝ q6 q169)
   have q405 := Cash.Proof.right0 _ _ _ _ _ q404 (@Cash.Proof.aj ℝ q6 q169 q374)
   let q406 := Cash.Proof.node q169 q374
   have q407 := Cash.Proof.both _ _ _ _ _ _ _ q405 q400 (@Cash.Proof.aj ℝ q6 q406 q190)
   have q408 := @Cash.Proof.cLeaf ℝ q6 q156 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q409 := @Cash.Proof.cLeaf ℝ q6 q130 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q410 := @Cash.Proof.right0 ℝ _ q131 q392 q201 Cash.Proof.z q392 q409 (@Cash.Proof.azl ℝ q6 q392)
   have q411 := @Cash.Proof.both ℝ _ q200 q201 q157 q394 Cash.Proof.z q392 q392 q408 q410 (@Cash.Proof.azl ℝ q6 q392)
   have q412 := @Cash.Proof.cLeaf ℝ q6 q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q413 := @Cash.Proof.right0 ℝ _ q153 q380 q195 Cash.Proof.z q380 q412 (@Cash.Proof.azl ℝ q6 q380)
   have q414 := @Cash.Proof.cLeaf ℝ q6 q110 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q415 := @Cash.Proof.right0 ℝ _ q111 q384 q196 Cash.Proof.z q384 q414 (@Cash.Proof.azl ℝ q6 q384)
   let q416 := Cash.Proof.node q380 q384
   have q417 := @Cash.Proof.both ℝ _ q195 q196 q386 q387 q380 q384 q416 q413 q415 (@Cash.Proof.aj ℝ q6 q380 q384)
   have q418 := Cash.Proof.both _ _ _ _ _ _ _ q417 q411 (@Cash.Proof.aj ℝ q6 q416 q392)
   have q419 := Cash.Proof.both _ _ _ _ _ _ _ q407 q418 (@Cash.Proof.aj ℝ _ _ _)
   have q420 := @Cash.Proof.cLeaf ℝ q6 q168 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q421 := @Cash.Proof.cLeaf ℝ q6 q76 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q422 := @Cash.Proof.both ℝ _ q403 q77 q169 q374 Cash.Proof.z Cash.Proof.z Cash.Proof.z q420 q421 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q423 := @Cash.Proof.both ℝ _ (Cash.Proof.node q403 q77) q125 q406 q190 Cash.Proof.z Cash.Proof.z Cash.Proof.z q422 q188 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q424 := @Cash.Proof.cLeaf ℝ q6 q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q425 := @Cash.Proof.cLeaf ℝ q6 q71 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q426 := @Cash.Proof.cLeaf ℝ q6 q331 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q427 := @Cash.Proof.both ℝ _ q72 (Cash.Proof.leaf ⟨0, 2, 0⟩ q331) q380 q384 Cash.Proof.z Cash.Proof.z Cash.Proof.z q425 q426 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q428 := Cash.Proof.both _ _ _ _ _ _ _ q427 q424 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q429 := Cash.Proof.both _ _ _ _ _ _ _ q423 q428 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q431 := fun (q1 : ¬q3 * q4 ≤ t * (q3 * (q5 - p.δ) ^ 2) + (1 - t) * (q3 * (DFunLike.coe z i - p.δ) ^ 2)) => have q206 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q205 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q430 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q82 (Cash.Proof.hadd _ _ _ _ _ q206 q398 q419) q429 :); (Cash.Proof.hfalse q430 :)
   exact Classical.byContradiction q431)

lemma expense (z : Stock E) (hx : On p.s x) {g : ℝ}
    (hg : bill (p.price z) x < g) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), p.cost (z + r • x) < p.cost z + r*g := by
  let b := bill (p.price z) x
  let c := ∑ i ∈ p.s, p.w i / p.δ * (x i)^2
  have h : Tendsto (fun r : ℝ => b + r*c) (𝓝[>] 0) (𝓝 b) := by
    have t : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using (t.mul_const c).const_add b
  filter_upwards [self_mem_nhdsWithin,h.eventually (gt_mem_nhds hg)] with r hr hr'
  refine lt_of_eq_of_lt ?_ (add_lt_add_right (mul_lt_mul_of_pos_left hr' hr) (p.cost z))
  unfold cost b c
  simp only [hx.cost, Finset.mul_sum, ← Finset.sum_add_distrib]

  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := p.w i
   let q3 := q2 / p.δ
   let q4 := DFunLike.coe z i
   let q5 := DFunLike.coe x i
   let q6 := q3 * (q4 + r * q5 - p.δ) ^ 2
   let q7 := DFunLike.coe x i * price p z i + r * (q3 * DFunLike.coe x i ^ 2)
   let q8 := q3 * (DFunLike.coe z i - p.δ) ^ 2 + r * q7
   let q10 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q11 := p.δ⁻¹
   let q12 := Cash.Proof.pre q11 1 Cash.Proof.eps
   have q13 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q12)
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
   have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q2) (@Cash.Proof.normAtom ℝ q10 q11) q14
   have q16 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre p.δ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 p.δ) q16
   have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q4) q17 (@Cash.Proof.ajs ℝ _ _ _)
   have q19 := Cash.Proof.preB p.δ _ _ _ 1 1 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
   have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q19 rfl
   let q21 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q22 := Cash.Proof.preL p.δ _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q21)
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q22 rfl
   let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.δ 2 Cash.Proof.eps)
   let q25 := Cash.Proof.pre p.δ 1 q21
   let q26 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
   have q27 := Cash.Proof.mulR _ _ _ _ _ _ q20 q23 (@Cash.Proof.aj ℝ q10 q24 q26)
   have q28 := Cash.Proof.preR p.δ _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q21)
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q28 rfl
   have q30 := Cash.Proof.preB q4 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
   let q32 := Cash.Proof.pre q4 2 Cash.Proof.eps
   let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ q32
   have q34 := Cash.Proof.mulR _ _ _ _ _ _ q29 q31 (@Cash.Proof.ajs ℝ q10 q26 q33)
   have q35 := @Cash.Proof.aLeaf ℝ q10 q25 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q36 := Cash.Proof.leaf ⟨0, 2, 0⟩ q25
   have q37 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q24 q33) q36
   have q38 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q24 q33) q35 q37
   have q39 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q18) (Cash.Proof.mulL _ _ _ _ _ _ q27 q34 q38)
   have q40 := Cash.Proof.preR p.δ _ _ _ 2 (@Cash.Proof.epsR ℝ q10 q12)
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q40) (@Eq.refl Bool true)
   have q42 := Cash.Proof.preL q11 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q32)
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q42) (@Eq.refl Bool true)
   have q44 := Cash.Proof.mulR _ _ _ _ _ _ q41 q43 (@Cash.Proof.ajs ℝ _ _ _)
   have q45 := Cash.Proof.preL q11 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q21)
   have q46 := Cash.Proof.preL q2 _ _ _ 1 (Cash.Proof.preR p.δ _ _ _ 1 q45)
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q46 (@Eq.refl Bool true)
   have q48 := Cash.Proof.mulR _ _ _ _ _ _ q44 q47 (@Cash.Proof.ajs ℝ _ _ _)
   have q49 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q10 q2 p.δ) q15) q39 q48
   have q50 := Cash.Proof.preR p.δ _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q12)
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q50) (@Eq.refl Bool true)
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.preL ℝ _ q2 q12 q21 _ 1 q45) rfl
   let q53 := Cash.Proof.pre q11 1 q21
   have q54 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre p.δ 1 q12))) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre q2 1 q53))
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 (Cash.Proof.pre q2 1 q12)) (@Eq.refl Bool true)
   have q56 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q10 2) (Eq.trans (@Cash.Rules.div_rule ℝ q10 q2 p.δ) q15) q55
   have q57 := Cash.Proof.normMul _ _ _ _ _ q56 q18 (Cash.Proof.mulR _ _ _ _ _ _ q51 q52 q54)
   let q58 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q59 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q58)
   have q60 := Cash.Proof.preR q2 _ _ _ 1 (Cash.Proof.preR q11 _ _ _ 1 q59)
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q60 rfl
   have q62 := Cash.Proof.preR q11 _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q58)
   have q63 := Cash.Proof.preR q2 _ _ _ 1 (Cash.Proof.preR p.δ _ _ _ 1 q62)
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q63 (@Eq.refl Bool true)
   have q65 := Cash.Proof.mulR _ _ _ _ _ _ q61 q64 (@Cash.Proof.aj ℝ _ _ _)
   have q66 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q5) q57 q65
   have q67 := @Cash.Proof.epsL ℝ q10 (Cash.Proof.pre q5 2 Cash.Proof.eps)
   have q68 := Cash.Proof.preL q2 _ _ _ 1 (Cash.Proof.preL q11 _ _ _ 1 q67)
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 (@Eq.refl Bool true)
   have q70 := Cash.Proof.preB q5 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
   have q72 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ q5 _ (@Cash.Proof.normAtom ℝ q10 q5)) q71
   have q73 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q10 q2 p.δ) q15) q72 q69
   have q74 := Cash.Proof.preR q11 _ _ _ 1 (Cash.Proof.preL r _ _ _ 1 q67)
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q74) (@Eq.refl Bool true)
   have q76 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 r) q73 q75
   have q77 := Cash.Proof.normAdd _ _ _ _ _ q66 q76 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q78 := Cash.Proof.preL r _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q58)
   have q79 := Cash.Proof.preR q11 _ _ _ 1 (Cash.Proof.preR q4 _ _ _ 1 q78)
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q79) rfl
   have q81 := Cash.Proof.preR q11 _ _ _ 1 (Cash.Proof.preB r _ _ _ 1 1 q67)
   have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q81) (@Eq.refl Bool true)
   have q83 := Cash.Proof.mulR _ _ _ _ _ _ q80 q82 (@Cash.Proof.ajs ℝ _ _ _)
   have q84 := Cash.Proof.preR p.δ _ _ _ 1 (Cash.Proof.preR q11 _ _ _ 1 q78)
   have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q84) (@Eq.refl Bool true)
   have q86 := Cash.Proof.mulR _ _ _ _ _ _ q83 q85 (@Cash.Proof.ajs ℝ _ _ _)
   have q87 := Cash.Proof.normMul _ q7 _ _ _ (@Cash.Proof.normAtom ℝ q10 r) q77 q86
   have q88 := Cash.Proof.normAdd _ _ _ _ _ q49 q87 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q78 rfl
   have q90 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 r) (@Cash.Proof.normAtom ℝ q10 q5) q89
   let q91 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
   let q92 := Cash.Proof.pre r 1 q58
   let q93 := Cash.Proof.leaf ⟨1, 0, 0⟩ q92
   have q94 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q4) q90 (@Cash.Proof.ajs ℝ q10 q91 q93)
   have q95 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.node q93 q91) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre p.δ 1 Cash.Proof.eps))
   have q96 := Cash.Proof.normPowOne _ _ (Cash.Proof.normSub _ _ _ _ _ q94 q17 q95)
   have q97 := Cash.Proof.preL p.δ _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q92)
   have q98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q97 rfl
   let q99 := Cash.Proof.pre p.δ 1 q92
   let q100 := Cash.Proof.leaf ⟨0, 1, 0⟩ q99
   have q101 := Cash.Proof.mulR _ _ _ _ _ _ q98 q23 (@Cash.Proof.ajs ℝ q10 q100 q26)
   have q102 := Cash.Proof.mulR _ _ _ _ _ _ q20 q101 (@Cash.Proof.aj ℝ _ q24 _)
   have q103 := Cash.Proof.preR p.δ _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q92)
   have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q103 rfl
   have q105 := @Cash.Proof.mulL ℝ _ q93 q91 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre p.δ 1 Cash.Proof.eps)) q100 q26 (Cash.Proof.node q26 q100) q104 q29 (@Cash.Proof.ajs ℝ q10 q100 q26)
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB r _ _ _ 1 1 q70) rfl
   have q107 := Cash.Proof.preR q4 _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q92)
   have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q107 rfl
   let q109 := Cash.Proof.pre r 2 (Cash.Proof.pre q5 2 Cash.Proof.eps)
   let q110 := Cash.Proof.leaf ⟨1, 0, 0⟩ q109
   let q111 := Cash.Proof.pre q4 1 q92
   let q112 := Cash.Proof.leaf ⟨1, 0, 0⟩ q111
   have q113 := Cash.Proof.mulR _ _ _ _ _ _ q106 q108 (@Cash.Proof.ajs ℝ q10 q110 q112)
   have q114 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q92)
   have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q114 rfl
   have q116 := @Cash.Proof.mulR ℝ _ q93 q91 q91 q112 q33 (Cash.Proof.node q112 q33) q115 q31 (@Cash.Proof.aj ℝ q10 q112 q33)
   have q117 := @Cash.Proof.aLeaf ℝ q10 q111 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q118 := Cash.Proof.leaf ⟨2, 0, 0⟩ q111
   let q119 := Cash.Proof.node q110 q33
   have q120 := Cash.Proof.both _ _ _ _ _ _ _ q117 (@Cash.Proof.aj ℝ q10 q110 q33) (@Cash.Proof.aj ℝ q10 q118 q119)
   have q121 := Cash.Proof.mulR _ _ _ _ _ _ q105 (Cash.Proof.mulL _ _ _ _ _ _ q113 q116 q120) (@Cash.Proof.ajs ℝ _ _ _)
   let q122 := Cash.Proof.node q118 q24
   have q123 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q24 q118) (@Cash.Proof.aj ℝ q10 q122 q119)
   have q124 := @Cash.Proof.aLeaf ℝ q10 q99 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q125 := Cash.Proof.leaf ⟨0, 2, 0⟩ q99
   have q126 := Cash.Proof.both _ _ _ _ _ _ _ q35 q124 (@Cash.Proof.aj ℝ q10 q36 q125)
   have q127 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q122 q119) (Cash.Proof.node q36 q125)
   have q128 := Cash.Proof.mulL _ _ _ _ _ _ q102 q121 (Cash.Proof.both _ _ _ _ _ _ _ q123 q126 q127)
   have q129 := @Cash.Proof.preL ℝ _ q11 Cash.Proof.eps q111 q111 1 (@Cash.Proof.epsL ℝ q10 q111)
   let q130 := Cash.Proof.pre q11 1 q111
   have q131 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.preL ℝ _ q2 q12 q111 q130 1 q129) (@Eq.refl Bool true)
   have q132 := Cash.Proof.mulR _ _ _ _ _ _ q131 q41 (@Cash.Proof.aj ℝ _ _ _)
   have q133 := Cash.Proof.preL q11 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q109)
   have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q133) (@Eq.refl Bool true)
   have q135 := Cash.Proof.mulR _ _ _ _ _ _ q134 q43 (@Cash.Proof.ajs ℝ _ _ _)
   have q136 := Cash.Proof.mulR _ _ _ _ _ _ q132 q135 (@Cash.Proof.ajs ℝ _ _ _)
   have q137 := Cash.Proof.preL q11 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q92)
   have q138 := Cash.Proof.preL q2 _ _ _ 1 (Cash.Proof.preR p.δ _ _ _ 1 q137)
   have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q138 (@Eq.refl Bool true)
   have q140 := Cash.Proof.mulR _ _ _ _ _ _ q47 q139 (@Cash.Proof.aj ℝ _ _ _)
   have q141 := Cash.Proof.mulR _ _ _ _ _ _ q136 q140 (@Cash.Proof.ajs ℝ _ _ _)
   have q142 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q10 q2 p.δ) q15) (Cash.Proof.powDouble _ _ _ _ q96 q128) q141
   have q143 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre q2 1 (Cash.Proof.pre p.δ 1 q53)) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q144 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre q2 1 (Cash.Proof.pre p.δ 1 (Cash.Proof.pre q11 1 q92))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q145 := Cash.Proof.both _ _ _ _ _ _ _ q143 q144 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q146 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre q2 1 (Cash.Proof.pre q11 1 q32)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q147 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre q2 1 (Cash.Proof.pre q11 1 q109)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q148 := Cash.Proof.both _ _ _ _ _ _ _ q146 q147 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q149 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre q2 1 q130) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q150 := @Cash.Proof.cLeaf ℝ q10 (Cash.Proof.pre q2 1 (Cash.Proof.pre p.δ 2 q12)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q151 := Cash.Proof.both _ _ _ _ _ _ _ q149 q150 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q152 := Cash.Proof.both _ _ _ _ _ _ _ q148 q151 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q153 := Cash.Proof.both _ _ _ _ _ _ _ q145 q152 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q154 := Cash.Proof.normSub _ _ _ _ _ q88 (Cash.Proof.normNeg _ _ _ q142 q153) q153
   have q155 := fun (q9 : Cash.Proof.cmp Cash.Proof.Kind.gt q6 q8) => Cash.Proof.certify _ _ _ _ q154 q9
   have q158 := fun (q156 : Cash.Proof.cmp Cash.Proof.Kind.gt q8 q6) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q6 q8 _ _ _ q142 (@Cash.Proof.normNeg ℝ _ q8 _ _ q88 q153) q153) q156
   have q160 := @Cash.Proof.mzl ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q161 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q10) q160
   have q163 := fun (q159 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q162 := (Cash.Proof.hadd _ _ _ _ _ q159 q161 (@Cash.Proof.azl ℝ q10 Cash.Proof.z) :); (Cash.Proof.hfalse q162 :)
   have q166 := fun (q1 : ¬q6 = q8) => have q164 := (Or.resolve_left (Or.imp q155 q158 (Cash.Proof.neCases _ _ _ q1)) q163 :); have q165 := (Cash.Proof.hadd _ _ _ _ _ q164 (@Cash.Proof.hz ℝ q10) (@Cash.Proof.azl ℝ q10 Cash.Proof.z) :);
     (Cash.Proof.hfalse q165 :)
   exact Classical.byContradiction q166)

structure Inside (z : Stock E) : Prop extends p.Ok z where
  interior : ∀ i ∈ p.s, 0 < z i ∧ z i < 2*p.δ

lemma feasible (hz : p.Inside z) (hx : On p.s x) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), p.Ok (z + r • x) := by
  have H : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i ∈ p.s, (z + r • x) i ∈ Set.Icc 0 (2*p.δ) := by
    refine (eventually_all_finset _).mpr (fun i hi => ?_)
    have t : Tendsto (fun r : ℝ => (z + r • x) i) (𝓝 0) (𝓝 (z i)) := by
      have u : Continuous (fun r : ℝ => z i + r * x i) := by fun_prop
      simpa using u.tendsto 0
    exact t.eventually (Icc_mem_nhds (hz.interior i hi).1 (hz.interior i hi).2)
  filter_upwards [H.filter_mono nhdsWithin_le_nhds] with r hr
  have hon := hz.on.add (hx.smul r)
  have hh i : (z + r • x) i ∈ Set.Icc 0 (2*p.δ) := by
    by_cases hi : i ∈ p.s
    · exact hr i hi
    rw [hon i hi]; exact ⟨le_rfl, by (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      have q6 := fun (q1 : ¬0 ≤ 2 * p.δ) => have q3 : (0 : ℝ) < p.δ := ((@small E p) :); have q4 : ((2 * p.δ) : ℝ) < 0 := ((not_le.mp q1) :);
                                        (lt_irrefl _ (by linear_combination q3 + (1 / 2) * q4 : (0 : ℝ) < 0) :)
                                      exact Classical.byContradiction q6)⟩
  exact ⟨hon, fun i => (hh i).1, fun i => (hh i).2⟩


lemma reset (hz : p.Ok z) {i} (hi : i ∈ p.s) :
    let x := z + (p.δ - z i) • lot i
    p.Ok x ∧ p.cost z - p.cost x = p.w i / p.δ * (z i - p.δ)^2 := by
  classical
  intro x
  have e : x i = p.δ := by simp [x, lot_apply]
  have eq j (hj : j ≠ i) : x j = z j := by simp [x, lot_apply,hj.symm]
  have b j : 0 ≤ x j ∧ x j ≤ 2*p.δ := by
    obtain rfl|hne := eq_or_ne j i
    · constructor <;> (first
                       | (set_option backward.isDefEq.respectTransparency false in
                          have q5 := fun (q1 : ¬0 ≤ DFunLike.coe x j) => have q2 : (0 : ℝ) < p.δ := ((@small E p) :); have q3 : ((DFunLike.coe x j) : ℝ) < 0 := ((not_le.mp q1) :);
                            (lt_irrefl _ (by linear_combination (-(1)) * e + q2 + q3 : (0 : ℝ) < 0) :)
                          exact Classical.byContradiction q5)
                       | (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          have q6 := fun (q1 : ¬DFunLike.coe x j ≤ 2 * p.δ) => have q3 : ((2 * p.δ) : ℝ) < (DFunLike.coe x j) := ((not_le.mp q1) :); have q4 : (0 : ℝ) < p.δ := ((@small E p) :);
                            (lt_irrefl _ (by linear_combination e + q3 + q4 : (0 : ℝ) < 0) :)
                          exact Classical.byContradiction q6))
    rw [eq j hne]
    exact ⟨hz.lo j,hz.hi j⟩
  refine ⟨⟨fun j hj => (eq j (ne_of_mem_of_not_mem hi hj).symm).trans (hz.on j hj),
    fun j => (b j).1, fun j => (b j).2⟩, ?_⟩
  unfold cost
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i hi (by
    intro j _ hj; rw [eq j hj,sub_self]), e]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := p.w i
   let q3 := q2 / p.δ * (DFunLike.coe z i - p.δ) ^ 2
   let q4 := q3 - q2 / p.δ * (p.δ - p.δ) ^ 2
   let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q7 := p.δ⁻¹
   let q8 := Cash.Proof.pre q7 1 Cash.Proof.eps
   have q9 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q8)
   have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
   have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 q7) q10
   have q12 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre p.δ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 p.δ) q12
   have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (DFunLike.coe z i)) q13 (@Cash.Proof.ajs ℝ _ _ _)
   have q15 := Cash.Proof.preB p.δ _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q15 rfl
   let q17 := Cash.Proof.pre (DFunLike.coe z i) 1 Cash.Proof.eps
   have q18 := Cash.Proof.preL p.δ _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q17)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q18 rfl
   let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.δ 2 Cash.Proof.eps)
   let q21 := Cash.Proof.pre p.δ 1 q17
   let q22 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
   have q23 := Cash.Proof.mulR _ _ _ _ _ _ q16 q19 (@Cash.Proof.aj ℝ q6 q20 q22)
   have q24 := Cash.Proof.preR p.δ _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q17)
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q24 rfl
   have q26 := Cash.Proof.preB (DFunLike.coe z i) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
   let q28 := Cash.Proof.pre (DFunLike.coe z i) 2 Cash.Proof.eps
   let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
   have q30 := Cash.Proof.mulR _ _ _ _ _ _ q25 q27 (@Cash.Proof.ajs ℝ q6 q22 q29)
   have q31 := @Cash.Proof.aLeaf ℝ q6 q21 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q32 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q20 q29) (Cash.Proof.leaf ⟨0, 2, 0⟩ q21)
   have q33 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q20 q29) q31 q32
   have q34 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q14) (Cash.Proof.mulL _ _ _ _ _ _ q23 q30 q33)
   have q35 := Cash.Proof.preR p.δ _ _ _ 2 (@Cash.Proof.epsR ℝ q6 q8)
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q35) (@Eq.refl Bool true)
   have q37 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q28)
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q37) (@Eq.refl Bool true)
   have q39 := Cash.Proof.mulR _ _ _ _ _ _ q36 q38 (@Cash.Proof.ajs ℝ _ _ _)
   have q40 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q17)
   have q41 := Cash.Proof.preL q2 _ _ _ 1 (Cash.Proof.preR p.δ _ _ _ 1 q40)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q41 (@Eq.refl Bool true)
   have q43 := Cash.Proof.mulR _ _ _ _ _ _ q39 q42 (@Cash.Proof.ajs ℝ _ _ _)
   have q44 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 q2 p.δ) q11) q34 q43
   have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 p.δ) q13 q12
   have q46 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q45) (@Cash.Proof.mzl ℝ q6 Cash.Proof.z)
   have q47 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 q2 p.δ) q11) q46 (@Cash.Proof.mzr ℝ _ _)
   have q48 := Cash.Proof.normNeg _ _ _ q47 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q49 := Cash.Proof.normSub _ _ _ _ _ q44 q48 (@Cash.Proof.azr ℝ _ _)
   have q50 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q2 1 (Cash.Proof.pre p.δ 1 (Cash.Proof.pre q7 1 q17))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q51 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q2 1 (Cash.Proof.pre q7 1 q28)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q52 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q2 1 (Cash.Proof.pre p.δ 2 q8)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q53 := Cash.Proof.both _ _ _ _ _ _ _ q51 q52 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q54 := Cash.Proof.both _ _ _ _ _ _ _ q50 q53 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q55 := Cash.Proof.normSub _ _ _ _ _ q44 (Cash.Proof.normNeg _ _ _ q49 q54) q54
   have q56 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q3) => Cash.Proof.certify _ _ _ _ q55 q5
   have q59 := fun (q57 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q4) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q4 q3 _ _ _ q49 (@Cash.Proof.normNeg ℝ _ q3 _ _ q44 q54) q54) q57
   have q61 := @Cash.Proof.mzl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q62 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q6) q61
   have q64 := fun (q60 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q63 := (Cash.Proof.hadd _ _ _ _ _ q60 q62 (@Cash.Proof.azl ℝ q6 Cash.Proof.z) :); (Cash.Proof.hfalse q63 :)
   have q67 := fun (q1 : ¬q4 = q3) => have q65 := (Or.resolve_left (Or.imp q56 q59 (Cash.Proof.neCases _ _ _ q1)) q64 :); have q66 := (Cash.Proof.hadd _ _ _ _ _ q65 (@Cash.Proof.hz ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z) :);
     (Cash.Proof.hfalse q66 :)
   exact Classical.byContradiction q67)

abbrev Dom := E → Set.Icc (0:ℝ) (2*p.δ)

instance : Nonempty p.Dom := ⟨fun _ => ⟨0, le_rfl, by (set_option backward.isDefEq.respectTransparency false in
                                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                       have q6 := fun (q1 : ¬0 ≤ 2 * p.δ) => have q3 : (0 : ℝ) < p.δ := ((@small E p) :); have q4 : ((2 * p.δ) : ℝ) < 0 := ((not_le.mp q1) :);
                                                         (lt_irrefl _ (by linear_combination q3 + (1 / 2) * q4 : (0 : ℝ) < 0) :)
                                                       exact Classical.byContradiction q6)⟩⟩

def stock (t : p.Dom) : Stock E :=
  ∑ i ∈ p.s, (t i).val • lot i


lemma offers : Offers p.stock :=
  Offers.sum (fun i _ => (Offers.const _).smul (by fun_prop))

lemma stock_ok (t : p.Dom) : p.Ok (p.stock t) := by
  classical
  have e i : p.stock t i = if i ∈ p.s then (t i).val else 0 := by
    simp [stock,lot_apply]
  refine ⟨fun i h => by simp [e,h], ?_, ?_⟩
  · exact Finset.sum_nonneg (fun i _ => smul_nonneg (t i).property.1 (lot_nn i))
  · intro i
    rw [e]
    split
    · exact (t i).property.2
    · (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q6 := fun (q1 : ¬0 ≤ 2 * p.δ) => have q3 : (0 : ℝ) < p.δ := ((@small E p) :); have q4 : ((2 * p.δ) : ℝ) < 0 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 + (1 / 2) * q4 : (0 : ℝ) < 0) :)
       exact Classical.byContradiction q6)

lemma exists_stock (h : p.Ok z) : ∃ t, p.stock t = z :=
  ⟨fun i => ⟨z i,h.lo i,h.hi i⟩, h.on.expand.symm⟩

lemma continuous : Continuous (fun t => p.cost (p.stock t)) :=
  continuous_finsetSum _ (fun i _ =>
    continuous_const.mul (((p.offers.cont i).sub continuous_const).pow _))

end Penalty
end OAI.NumberTheory.RankCircuits.PF
