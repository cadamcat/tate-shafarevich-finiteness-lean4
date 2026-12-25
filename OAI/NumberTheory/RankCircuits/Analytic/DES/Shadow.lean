-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Fade
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Zeta
open scoped Topology

/-- Low diagonal. -/
def down (K : Type) [Field K] [NumberField K] (A : Band) (m : ℕ) :=
  (m : ℝ)^2 * kernel K A A 0 0 / 2

/-- Analytic shadow of Fade (static). -/
structure Shadow (K : Type) [Field K] [NumberField K] (D : ℝ) (A : Band) (m : ℕ) (H : ℝ)
    : Prop where
  shelf : Shelf D A
  low : 0 < m
  law : ∀ M η : ℝ, 0 ≤ M → 0 < η →
    ∃ C L : ℝ, 0 ≤ C ∧ 1 ≤ L ∧
    ∀ {t f}, Gaps L t → ReadyRH K t → Amount M t m f →
    ∀ a, (∀ i ∈ insert 0 t, Hue K (a i)) →
      0 ≤ down K A m + H + C * energyFee t f + payPairs t f (ideal K A a) + η

variable {D : ℝ} {A B : Band}

def envelope (K : Type) [Field K] [NumberField K] (D : ℝ) :=
  (∑' w : Spectrum K, w.mass) * (2*D)^2

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

lemma envelope_bound (s : Shelf D A) (r : Shelf D B) {i j : ℝ} (h : i = j ∨ RH K) :
    |kernel K A B i j| ≤ envelope K D := by
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  refine (kernel_sum K A B i j).norm_le_of_bounded ((summable_mass K).hasSum.mul_right _) ?_
  intro w
  have e : (j-i)*(w.z.re-1/2) = 0 := h.elim (fun g => by (set_option backward.isDefEq.respectTransparency false in
                                                          rename_i qi1 qi2 _
                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                          let q3 := (j - i) * ((Spectrum.z w).re - 1 / 2)
                                                          let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                          let q5 := Cash.Proof.pre i 1 Cash.Proof.eps
                                                          have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 i) q6
                                                          let q8 := Cash.Proof.pre j 1 Cash.Proof.eps
                                                          let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                                          let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
                                                          have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 j) q7 (@Cash.Proof.ajs ℝ q4 q9 q10)
                                                          have q12 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.eq _ _ _ q11 g
                                                          have q13 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                          have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                                                          let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                                          let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                                          have q17 := Cash.Proof.mulL _ _ _ _ _ _ q13 q14 (@Cash.Proof.aj ℝ q4 q15 q16)
                                                          have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                          let q19 := Cash.Proof.pre (Spectrum.z w).re 1 Cash.Proof.eps
                                                          have q20 := Cash.Proof.preL i _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q19)
                                                          have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q20 rfl
                                                          let q22 := Cash.Proof.pre i 1 q19
                                                          let q23 := Cash.Proof.leaf ⟨0, 2, 0⟩ q22
                                                          have q24 := Cash.Proof.mulR _ _ _ _ _ _ q18 q21 (@Cash.Proof.ajs ℝ q4 q15 q23)
                                                          have q25 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                                                          have q26 := Cash.Proof.preL j _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q19)
                                                          have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) q26 rfl
                                                          let q28 := Cash.Proof.pre j 1 q19
                                                          let q29 := Cash.Proof.leaf ⟨2, 0, 0⟩ q28
                                                          have q30 := Cash.Proof.mulR _ _ _ _ _ _ q25 q27 (@Cash.Proof.ajs ℝ q4 q16 q29)
                                                          have q31 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q23 q15) (Cash.Proof.node q29 q16)
                                                          have q32 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q12 q17) (Cash.Proof.mulL _ _ _ _ _ _ q24 q30 q31)
                                                          have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q22) (@Eq.refl Bool true)
                                                          have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                          let q35 := Cash.Proof.leaf ⟨2, 0, 0⟩ q22
                                                          have q36 := Cash.Proof.mulL _ _ _ _ _ _ q33 q34 (@Cash.Proof.aj ℝ q4 q35 q10)
                                                          have q37 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q28) (@Eq.refl Bool true)
                                                          have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                                                          let q39 := Cash.Proof.leaf ⟨0, 2, 0⟩ q28
                                                          have q40 := Cash.Proof.mulL _ _ _ _ _ _ q37 q38 (@Cash.Proof.aj ℝ q4 q39 q9)
                                                          have q41 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q35 q10) (Cash.Proof.node q39 q9)
                                                          have q42 := Cash.Proof.heqMul _ _ _ q32 (Cash.Proof.mulL _ _ _ _ _ _ q36 q40 q41)
                                                          have q44 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                          have q45 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q44
                                                          have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                          have q47 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q45 q46
                                                          have q48 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                          have q49 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 1 2) q47) q48
                                                          have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ((Spectrum.z w).re)) q49 (@Cash.Proof.ajs ℝ _ _ _)
                                                          have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                          have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q20 rfl
                                                          let q53 := Cash.Proof.leaf ⟨1, 0, 1⟩ q5
                                                          let q54 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
                                                          have q55 := Cash.Proof.mulR _ _ _ _ _ _ q51 q52 (@Cash.Proof.ajs ℝ q4 q53 q54)
                                                          have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                                                          have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
                                                          let q58 := Cash.Proof.leaf ⟨0, 1, 1⟩ q8
                                                          let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
                                                          have q60 := Cash.Proof.mulR _ _ _ _ _ _ q56 q57 (@Cash.Proof.ajs ℝ q4 q58 q59)
                                                          have q61 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q54 q53) (Cash.Proof.node q59 q58)
                                                          have q62 := Cash.Proof.normMul _ _ _ _ _ q11 q50 (Cash.Proof.mulL _ _ _ _ _ _ q55 q60 q61)
                                                          have q63 := @Cash.Proof.cLeaf ℝ q4 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q64 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                          let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
                                                          have q66 := @Cash.Proof.both ℝ _ q54 q53 q65 (Cash.Proof.leaf ⟨0, 1, 1⟩ q5) Cash.Proof.z Cash.Proof.z Cash.Proof.z q63 q64 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                          have q67 := @Cash.Proof.cLeaf ℝ q4 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q68 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                          let q69 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
                                                          have q70 := @Cash.Proof.both ℝ _ q59 q58 q69 (Cash.Proof.leaf ⟨1, 0, 1⟩ q8) Cash.Proof.z Cash.Proof.z Cash.Proof.z q67 q68 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                          have q71 := Cash.Proof.both _ _ _ _ _ _ _ q66 q70 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                          have q72 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (Cash.Proof.normNeg _ _ _ q62 q71) (@Cash.Proof.azl ℝ _ _)
                                                          have q73 := fun (q43 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 0) => Cash.Proof.certify _ _ _ _ q72 q43
                                                          have q76 := fun (q74 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 q3) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ q62 (@Cash.Proof.normNeg ℝ _ _ _ _
                                                            (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q74
                                                          let q78 := Cash.Proof.node q65 (Cash.Proof.leaf ⟨0, 1, 1⟩ q5)
                                                          let q79 := Cash.Proof.node q69 (Cash.Proof.leaf ⟨1, 0, 1⟩ q8)
                                                          have q80 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q22) rfl
                                                          have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                          have q82 := @Cash.Proof.aj ℝ q4 q65 (Cash.Proof.leaf ⟨0, 1, 1⟩ q5)
                                                          have q83 := @Cash.Proof.mulL ℝ _ q23 q15 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q65 (Cash.Proof.leaf ⟨0, 1, 1⟩ q5) q78 q80 q81 q82
                                                          have q84 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q28) rfl
                                                          have q85 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                                                          have q86 := @Cash.Proof.aj ℝ q4 q69 (Cash.Proof.leaf ⟨1, 0, 1⟩ q8)
                                                          have q87 := @Cash.Proof.mulL ℝ _ q29 q16 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q69 (Cash.Proof.leaf ⟨1, 0, 1⟩ q8) q79 q84 q85 q86
                                                          have q88 := @Cash.Proof.mulL ℝ _ (Cash.Proof.node q23 q15) (Cash.Proof.node q29 q16) (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q78 q79 (Cash.Proof.node q78 q79) q83 q87
                                                            (@Cash.Proof.aj ℝ q4 q78 q79)
                                                          have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q22) rfl
                                                          have q90 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                          have q91 := @Cash.Proof.mulL ℝ _ q65 (Cash.Proof.leaf ⟨0, 1, 1⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q54 q53 (Cash.Proof.node q54 q53) q89 q90 (@Cash.Proof.aj ℝ q4 q54 q53)
                                                          have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q28) rfl
                                                          have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                                                          have q94 := @Cash.Proof.mulL ℝ _ q69 (Cash.Proof.leaf ⟨1, 0, 1⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q59 q58 (Cash.Proof.node q59 q58) q92 q93 (@Cash.Proof.aj ℝ q4 q59 q58)
                                                          have q95 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q32 q88) (Cash.Proof.mulL _ _ _ _ _ _ q91 q94 q61)
                                                          have q97 := fun (q77 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q78 q79)) => have q96 := (Cash.Proof.hadd _ _ _ _ _ q77 q95 (@Cash.Proof.both ℝ _ q78 q79 _ _ _ _ _
                                                            (@Cash.Proof.both ℝ _ q65 _ q54 q53 _ _ _ (@Cash.Proof.cLeaf ℝ _ q22 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q5 _ _ (@Eq.refl Bool true))
                                                            (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.both ℝ _ q69 _ q59 q58 _ _ _ (@Cash.Proof.cLeaf ℝ _ q28 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q8 _ _
                                                            (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q96 :)
                                                          have q99 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q22) rfl
                                                          have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                          have q101 := @Cash.Proof.mulL ℝ _ q54 q53 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q23 q15 (Cash.Proof.node q23 q15) q99 q100 (@Cash.Proof.aj ℝ q4 q23 q15)
                                                          have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q28) rfl
                                                          have q103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                                                          have q104 := @Cash.Proof.mulL ℝ _ q59 q58 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q29 q16 (Cash.Proof.node q29 q16) q102 q103 (@Cash.Proof.aj ℝ q4 q29 q16)
                                                          have q107 := fun (q1 : ¬q3 = 0) => have q98 := (Or.resolve_left (Or.imp q73 q76 (Cash.Proof.neCases _ _ _ q1)) q97 :); have q105 := (Cash.Proof.hmul _ _ _ _ _ q98
                                                            (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q101 q104 q31) :); have q106 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q42 q105
                                                            (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q35 q10 q23 q15 _ _ _ (@Cash.Proof.cLeaf ℝ _ q22 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q5 _ _
                                                            (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.both ℝ _ q39 q9 q29 q16 _ _ _ (@Cash.Proof.cLeaf ℝ _ q28 _ _ (@Eq.refl Bool true))
                                                            (@Cash.Proof.cLeaf ℝ _ q8 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q106 :)
                                                          exact Classical.byContradiction q107)) (fun g => by rw [g w]; (set_option backward.isDefEq.respectTransparency false in
                                                                                                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                                         let q3 := (j - i) * (1 / 2 - 1 / 2)
                                                                                                                         let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                                         have q6 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                                                                         have q7 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 2) q6
                                                                                                                         have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                                                                                                         have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q7 q8
                                                                                                                         have q10 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 2) q6
                                                                                                                         have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q10 q8
                                                                                                                         have q12 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                                                                         have q13 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 1 2) q11) q12
                                                                                                                         have q14 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 1 2) q9) q13 q12
                                                                                                                         have q15 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre i 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                                         have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 i) q15
                                                                                                                         have q17 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre j 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                                                                                           ⟨0, 1, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps))
                                                                                                                         have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 j) q16 q17
                                                                                                                         have q19 := @Cash.Proof.mzr ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps))
                                                                                                                           (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre j 1 Cash.Proof.eps)))
                                                                                                                         have q20 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q18 q14 q19) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                                                                         have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q20 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                                                                         have q22 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 0) => Cash.Proof.certify _ _ _ _ q21 q4
                                                                                                                         have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                                                                         have q25 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q18 q14 q19) q24
                                                                                                                           (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                                                                                         have q26 := fun (q23 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 q3) => Cash.Proof.certify _ _ _ _ q25 q23
                                                                                                                         have q28 := @Cash.Proof.mzl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                                                                         have q29 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q5) q28
                                                                                                                         have q31 := fun (q27 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) =>
                                                                                                                           have q30 := (Cash.Proof.hadd _ _ _ _ _ q27 q29 (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :); (Cash.Proof.hfalse q30 :)
                                                                                                                         have q34 := fun (q1 : ¬q3 = 0) => have q32 := (Or.resolve_left (Or.imp q22 q26 (Cash.Proof.neCases _ _ _ q1)) q31 :);
                                                                                                                           have q33 := (Cash.Proof.hadd _ _ _ _ _ q32 (@Cash.Proof.hz ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :);
                                                                                                                           (Cash.Proof.hfalse q33 :)
                                                                                                                         exact Classical.byContradiction q34))
  rw [norm_mul,norm_carrier,e,exp_zero,mul_one]
  exact norm_toll K s r w

lemma down_bound (s : Shelf D A) (m : ℕ) :
    |down K A m| ≤ (m : ℝ)^2 * envelope K D / 2 := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q4 := Cash.Proof.preB (Nat.cast m) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
   have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4 rfl
   let q6 := kernel K A A 0 0
   let q7 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q8 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q6) q8
   have q10 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q11 := Cash.Proof.pre |q6| 1 Cash.Proof.eps
   have q12 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
   have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (|q6|)) (Cash.Proof.normNeg _ _ _ q9 q10) q12
   have q14 := And.right (And.right (@Cash.Rules.abs_rule ℝ q3 q6))
   have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (And.left q14)
   have q16 := @Cash.Proof.preL ℝ _ (Nat.cast m) Cash.Proof.eps q11 q11 2 (@Cash.Proof.epsL ℝ q3 q11)
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 (@Eq.refl Bool true)
   have q18 := @Cash.Proof.preL ℝ _ (Nat.cast m) Cash.Proof.eps q7 q7 2 (@Cash.Proof.epsL ℝ q3 q7)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 (@Eq.refl Bool true)
   let q20 := Cash.Proof.pre (Nat.cast m) 2 q11
   let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
   let q22 := Cash.Proof.pre (Nat.cast m) 2 q7
   have q23 := @Cash.Proof.aj ℝ q3 q21 (Cash.Proof.leaf ⟨1, 0, 0⟩ q22)
   have q24 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.hsq _ _ q5) q15 (Cash.Proof.mulR _ _ _ _ _ _ q17 q19 q23)
   have q25 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast m))
   let q26 := Cash.Proof.pre (envelope K D) 1 Cash.Proof.eps
   have q27 := Cash.Proof.preL (Nat.cast m) _ _ _ 2 (@Cash.Proof.epsL ℝ q3 q26)
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
   have q29 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q25 q5) (@Cash.Proof.normAtom ℝ q3 (envelope K D)) q28
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
   have q31 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q30
   let q32 := Cash.Proof.pre (Nat.cast m) 2 q26
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q32) (@Eq.refl Bool true)
   have q34 := Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) (Cash.Proof.normMul _ _ _ _ _ q29 q31 q33)
   have q35 := @Cash.Proof.cLeaf ℝ q3 q32 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q36 := @Cash.Proof.normNeg ℝ _ (Nat.cast m ^ 2 * envelope K D / 2) (Cash.Proof.leaf ⟨1, 0, 1⟩ q32) (Cash.Proof.leaf ⟨0, 1, 1⟩ q32) q34 q35
   let q37 := Nat.cast m ^ 2 * q6
   let q38 := q37 / 2
   let q39 := |q38|
   let q40 := Cash.Proof.pre q39 1 Cash.Proof.eps
   have q41 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q40) (Cash.Proof.leaf ⟨0, 1, 1⟩ q32)
   have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q39) q36 q41
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q32) rfl
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q40) (@Eq.refl Bool true)
   have q46 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q32) (Cash.Proof.leaf ⟨2, 0, 0⟩ q40)
   let q49 := |q38|
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q22) (@Eq.refl Bool true)
   have q51 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q25 q5) (@Cash.Proof.normAtom ℝ q3 q6) q19
   have q52 := Eq.trans (@Cash.Rules.div_rule ℝ q3 q37 2) (Cash.Proof.normMul _ _ _ _ _ q51 q31 q50)
   have q53 := @Cash.Proof.cLeaf ℝ q3 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q54 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
   have q55 := @Cash.Proof.normNeg ℝ _ q39 (Cash.Proof.leaf ⟨1, 0, 0⟩ q40) q54 (@Cash.Proof.normAtom ℝ q3 q39) q53
   let q56 := Cash.Proof.leaf ⟨1, 0, 1⟩ q22
   have q57 := Cash.Proof.normSub _ _ _ _ _ q52 q55 (@Cash.Proof.ajs ℝ q3 q56 q54)
   have q59 := fun (q48 : q49 = q38) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q57 q48
   have q61 := @Cash.Proof.cLeaf ℝ q3 q22 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   let q62 := Cash.Proof.leaf ⟨0, 1, 1⟩ q22
   have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ q38 q56 q62 q52 q61) q55 (@Cash.Proof.ajs ℝ q3 q62 q54)
   have q65 := fun (q60 : q49 = -q38) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q63 q60
   have q66 := And.right (And.right (@Cash.Rules.abs_rule ℝ q3 q38))
   have q68 := And.left (And.right (@Cash.Rules.abs_rule ℝ q3 q6))
   have q69 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q6 _ _ _ (@Cash.Proof.normAtom ℝ q3 (|q6|)) q9 (@Cash.Proof.aj ℝ _ _ _)) q68
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q18 rfl
   let q71 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
   have q72 := Cash.Proof.mulR _ _ _ _ _ _ q17 q70 (@Cash.Proof.aj ℝ q3 q21 q71)
   have q73 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.hsq _ _ q5) q69 q72
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q20) (@Eq.refl Bool true)
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q22) rfl
   have q76 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 1⟩ q20) q62
   have q77 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q73 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q74 q75 q76)
   have q78 := @envelope_bound _ _ _ _ _ qi2 qi3 s s _ _ (@Or.inl _ (RH K) (@rfl ℝ 0))
   have q79 := @Cash.Proof.cLeaf ℝ q3 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q80 := @Cash.Proof.normNeg ℝ _ (|q6|) (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11) (@Cash.Proof.normAtom ℝ q3 (|q6|)) q79
   have q81 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
   have q82 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (envelope K D)) q80 q81
   have q83 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q82 q78
   have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q16 rfl
   have q85 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (Cash.Proof.leaf ⟨0, 1, 0⟩ q20)
   have q86 := Cash.Proof.hmul _ _ _ _ _ (Cash.Proof.hsq _ _ q5) q83 (Cash.Proof.mulR _ _ _ _ _ _ q28 q84 q85)
   have q87 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q20) rfl
   have q88 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 1⟩ q32) (Cash.Proof.leaf ⟨0, 1, 1⟩ q20)
   have q89 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q86 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q33 q87 q88)
   have q90 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q77 q89 (@Cash.Proof.right1 ℝ _ _ _ _ q62 _ (@Cash.Proof.left0 ℝ _ _ q62 _ _ q62 (@Cash.Proof.cLeaf ℝ _ q20 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q62))
     (@Cash.Proof.aj ℝ _ _ q62))
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q3 q40) rfl
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q22) rfl
   have q97 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ q40) q71
   have q102 := fun (q1 : ¬|down K A m| ≤ Nat.cast m ^ 2 * envelope K D / 2) => have q43 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q42 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q47 := (Cash.Proof.hmul _ _ _ _ _ q43
     (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q44 q45 q46) :); have q91 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q43 q90 (@Cash.Proof.right0 ℝ _ _ q62 _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _
     (@Cash.Proof.cLeaf ℝ _ q32 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ q62)) :); have q93 := (fun (q67 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q54 q56)) =>
     have q92 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q67 q91 (@Cash.Proof.both ℝ _ q54 q56 _ q62 _ _ _ (@Cash.Proof.cLeaf ℝ _ q40 _ _ (@Eq.refl Bool true)) q61 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q92 :) :);
     have q94 := (Or.resolve_left (Or.imp q59 q65 (And.right q66)) q93 :); have q98 := (Cash.Proof.heqMul _ _ _ q94 (Cash.Proof.mulL _ _ _ _ _ _ q95 q96 q97) :); have q99 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q98 q86
     (@Cash.Proof.both ℝ _ _ q71 _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.ajs ℝ _ q71 _) (@Cash.Proof.aj ℝ _ _ _)) :); have q100 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q47 q99
     (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q32 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q40 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :);
     have q101 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q24 q100 (@Cash.Proof.both ℝ _ q21 _ _ q71 _ _ _ (@Cash.Proof.cLeaf ℝ _ q20 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q22 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q101 :)
   exact Classical.byContradiction q102)

structure Settle (D : ℝ) (x : ℕ → Band) (A : Band) : Prop where
  shelf : ∀ n, Shelf D (x n)
  left : Tendsto (fun n => (x n).a) atTop (𝓝 A.a)
  right : Tendsto (fun n => (x n).b) atTop (𝓝 A.b)

variable {x y : ℕ → Band}

lemma Settle.light (p : Settle D x A) (z : ℂ) :
    Tendsto (fun n => flash (x n) z) atTop (𝓝 (flash A z)) :=
  ((((p.left.inv₀ A.pos.ne').log (up A).ne').ofReal.mul_const z).cexp).sub
    ((((p.right.inv₀ A.pos'.ne').log (vp A).ne').ofReal.mul_const z).cexp)

lemma settle_kernel (p : Settle D x A) (q : Settle D y B) (i j : ℝ) :
    Tendsto (fun n => kernel K (x n) (y n) i j) atTop (𝓝 (kernel K A B i j)) := by
  suffices h : Tendsto (fun n => (kernel K (x n) (y n) i j : ℂ)) atTop
      (𝓝 (kernel K A B i j : ℂ)) from (Complex.continuous_re.tendsto _).comp h
  rw [← (kernel_sum K A B i j).tsum_eq]
  refine Tendsto.congr (fun n => (kernel_sum K (x n) (y n) i j).tsum_eq) ?_
  apply tendsto_tsum_of_dominated_convergence
    (((summable_mass K).mul_right ((2*D)^2)).mul_right (exp |j-i|))
  · intro w
    exact (((p.light _).const_mul _).mul (q.light _)).mul_const _
  · refine Eventually.of_forall (fun n w => ?_)
    rw [norm_mul,norm_carrier]
    have := w.mass_pos
    gcongr
    · exact norm_toll K (p.shelf n) (q.shelf n) w
    · (set_option backward.isDefEq.respectTransparency false in
       rename_i qqi1 qqi2 qqi3
       have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let qq3 := |j - i|
       let qq4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
       let qq5 := Cash.Proof.pre i 1 Cash.Proof.eps
       have qq6 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let qq7 := Cash.Proof.pre j 1 Cash.Proof.eps
       have qq8 := @Cash.Proof.cLeaf ℝ qq4 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq9 := Cash.Proof.both _ _ _ _ _ _ _ qq6 qq8 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
       have qq10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ j i _ _ _ (@Cash.Proof.normAtom ℝ _ j) (@Cash.Proof.normNeg ℝ _ i _ _ (@Cash.Proof.normAtom ℝ _ i) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) qq9
       have qq11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq3) qq10 (@Cash.Proof.ajs ℝ _ _ _)
       have qq12 := And.left (And.right (@Cash.Rules.abs_rule ℝ qq4 (j - i)))
       have qq13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq11 qq12
       have qq14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z))
         (@Cash.Proof.azr ℝ _ _)) (And.left (@Zeta.Spectrum.strip _ _ qqi2 qqi3 w))
       let qq15 := Cash.Proof.pre (Spectrum.z w).re 1 Cash.Proof.eps
       have qq16 := Cash.Proof.preL i _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq15)
       have qq17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq16 rfl
       have qq18 := Cash.Proof.preL j _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq15)
       have qq19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq18 rfl
       let qq20 := Cash.Proof.pre i 1 qq15
       let qq21 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq20
       let qq22 := Cash.Proof.pre j 1 qq15
       let qq23 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq22
       have qq24 := Cash.Proof.mulL _ _ _ _ _ _ qq17 qq19 (@Cash.Proof.ajs ℝ qq4 qq21 qq23)
       have qq25 := Cash.Proof.preL qq3 _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq15)
       have qq26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq25 rfl
       let qq27 := Cash.Proof.node qq23 qq21
       let qq28 := Cash.Proof.pre qq3 1 qq15
       have qq29 := @Cash.Proof.ajs ℝ qq4 qq27 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq28)
       have qq30 := Cash.Proof.hmul _ _ _ _ _ qq13 qq14 (Cash.Proof.mulL _ _ _ _ _ _ qq24 qq26 qq29)
       have qq31 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq32 := @Cash.Proof.cLeaf ℝ qq4 qq7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have qq33 := Cash.Proof.both _ _ _ _ _ _ _ qq31 qq32 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
       let qq34 := Cash.Proof.pre qq3 1 Cash.Proof.eps
       let qq35 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq34
       let qq36 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq5
       let qq37 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq7
       let qq38 := Cash.Proof.node qq36 qq37
       have qq39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq3) (Cash.Proof.normNeg _ _ _ qq10 qq33) (@Cash.Proof.ajs ℝ qq4 qq35 qq38)
       have qq40 := And.right (And.right (@Cash.Rules.abs_rule ℝ qq4 (j - i)))
       have qq41 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq39 (And.left qq40)
       have qq42 := @Cash.Proof.cLeaf ℝ qq4 qq15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 ((Spectrum.z w).re)) qq42
       let qq44 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq15
       have qq45 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq44
       have qq46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq4) qq43 qq45
       have qq47 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq46 (And.right (@Zeta.Spectrum.strip _ _ qqi2 qqi3 w))
       have qq48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq5) rfl
       have qq49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq7) rfl
       have qq50 := Cash.Proof.mulL _ _ _ _ _ _ qq48 qq49 (@Cash.Proof.aj ℝ qq4 qq36 qq37)
       have qq51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq16 rfl
       have qq52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq18 rfl
       have qq53 := @Cash.Proof.mulL ℝ _ qq36 qq37 qq44 qq21 qq23 qq27 qq51 qq52 (@Cash.Proof.ajs ℝ qq4 qq21 qq23)
       have qq54 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq44 qq38 qq38 qq27 (Cash.Proof.node qq38 qq27) qq50 qq53 (@Cash.Proof.aj ℝ qq4 qq38 qq27)
       have qq55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq34) rfl
       have qq56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq25 rfl
       let qq57 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq28
       have qq58 := Cash.Proof.mulR _ _ _ _ _ _ qq55 qq56 (@Cash.Proof.ajs ℝ qq4 qq35 qq57)
       let qq59 := Cash.Proof.node qq37 qq57
       have qq60 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq4 qq37 qq57) (@Cash.Proof.aj ℝ qq4 qq36 qq59)
       let qq61 := Cash.Proof.node qq21 qq35
       have qq62 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq4 qq21 qq35) (@Cash.Proof.aj ℝ qq4 qq23 qq61)
       let qq63 := Cash.Proof.node qq36 qq59
       let qq64 := Cash.Proof.node qq23 qq61
       have qq65 := Cash.Proof.both _ _ _ _ _ _ _ qq60 qq62 (@Cash.Proof.aj ℝ qq4 qq63 qq64)
       have qq66 := Cash.Proof.hmul _ _ _ _ _ qq41 qq47 (Cash.Proof.mulL _ _ _ _ _ _ qq54 qq58 qq65)
       have qq67 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 i) qq31
       have qq68 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 j) qq67 (@Cash.Proof.ajs ℝ qq4 qq37 qq36)
       have qq69 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
       have qq70 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ qq4 2) qq69
       have qq71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
       have qq72 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ qq4) qq70 qq71
       have qq73 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
       have qq74 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq4 1 2) qq72) qq73
       have qq75 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 ((Spectrum.z w).re)) qq74 (@Cash.Proof.ajs ℝ _ _ _)
       have qq76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq5) rfl
       have qq77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq7) rfl
       have qq78 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 1⟩ qq5) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq7)
       have qq79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq16 rfl
       have qq80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq18 rfl
       let qq81 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq20
       let qq82 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq22
       have qq83 := Cash.Proof.mulL _ _ _ _ _ _ qq79 qq80 (@Cash.Proof.ajs ℝ qq4 qq81 qq82)
       let qq84 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ qq5) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq7)
       let qq85 := Cash.Proof.node qq82 qq81
       have qq86 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq76 qq77 qq78) qq83 (@Cash.Proof.aj ℝ qq4 qq84 qq85)
       have qq87 := @Cash.Proof.cLeaf ℝ qq4 qq34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq88 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq3) qq87
       let qq89 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq34
       let qq90 := Cash.Proof.node qq81 qq89
       have qq91 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq4 qq81 qq89) (@Cash.Proof.aj ℝ qq4 qq82 qq90)
       have qq92 := @Cash.Proof.aj ℝ qq4 qq84 (Cash.Proof.node qq82 qq90)
       have qq93 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ qq68 qq75 qq86) qq88 (Cash.Proof.left1 _ _ _ _ _ qq91 qq92)
       have qq95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq22) (@Eq.refl Bool true)
       have qq96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq20) (@Eq.refl Bool true)
       have qq97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq34) rfl
       let qq98 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq20
       let qq99 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq34
       have qq100 := Cash.Proof.mulL _ _ _ _ _ _ qq96 qq97 (@Cash.Proof.aj ℝ qq4 qq98 qq99)
       let qq101 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq22
       let qq102 := Cash.Proof.node qq98 qq99
       have qq103 := Cash.Proof.mulL _ _ _ _ _ _ qq95 qq100 (@Cash.Proof.aj ℝ qq4 qq101 qq102)
       have qq104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq5) rfl
       have qq105 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq7) rfl
       let qq106 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq5
       let qq107 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq7
       have qq108 := Cash.Proof.mulL _ _ _ _ _ _ qq104 qq105 (@Cash.Proof.aj ℝ qq4 qq106 qq107)
       let qq109 := Cash.Proof.node qq106 qq107
       have qq110 := @Cash.Proof.aj ℝ qq4 qq109 (Cash.Proof.node qq101 qq102)
       have qq112 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
       have qq113 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq3) qq112 (@Cash.Proof.azr ℝ qq4 qq35)
       have qq114 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq113 (And.left (@Cash.Rules.abs_rule ℝ qq4 (j - i)))
       have qq115 := @Cash.Proof.aLeaf ℝ qq4 qq34 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let qq116 := Cash.Proof.node qq98 qq89
       have qq117 := @Cash.Proof.left1 ℝ _ qq98 qq99 qq35 qq89 qq116 qq115 (@Cash.Proof.aj ℝ qq4 qq98 qq89)
       have qq118 := Cash.Proof.left1 _ _ _ _ _ qq117 (@Cash.Proof.aj ℝ qq4 qq101 qq116)
       let qq119 := Cash.Proof.node qq101 qq116
       have qq120 := Cash.Proof.left1 _ _ _ _ _ qq118 (@Cash.Proof.aj ℝ qq4 qq109 qq119)
       have qq122 := @Cash.Proof.left0 ℝ _ qq37 qq57 qq107 Cash.Proof.z qq57 qq8 (@Cash.Proof.azl ℝ qq4 qq57)
       have qq123 := @Cash.Proof.both ℝ _ qq36 qq59 qq106 qq107 Cash.Proof.z qq57 qq57 qq6 qq122 (@Cash.Proof.azl ℝ qq4 qq57)
       have qq124 := @Cash.Proof.aLeaf ℝ qq4 qq22 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
       have qq125 := @Cash.Proof.aLeaf ℝ qq4 qq20 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
       have qq126 := @Cash.Proof.both ℝ _ qq21 qq35 qq98 qq89 qq81 Cash.Proof.z qq81 qq125 qq87 (@Cash.Proof.azr ℝ qq4 qq81)
       have qq127 := @Cash.Proof.both ℝ _ qq23 qq61 qq101 qq116 qq82 qq81 qq85 qq124 qq126 (@Cash.Proof.aj ℝ qq4 qq82 qq81)
       have qq128 := @Cash.Proof.both ℝ _ qq63 qq64 qq109 qq119 qq57 qq85 (Cash.Proof.node qq57 qq85) qq123 qq127 (@Cash.Proof.aj ℝ qq4 qq57 qq85)
       have qq131 := fun (qq1 : ¬(j - i) * ((Spectrum.z w).re - 1 / 2) ≤ qq3) => have qq94 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq93 (@Cash.Proof.negLE ℝ _ _ qq3 qq1) :); have qq111 := (Cash.Proof.hmul _ _ _ _ _ qq94
         (@Cash.Proof.hpos ℝ qq4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq108 qq103 qq110) :); have qq121 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq111 qq114 qq120 :);
         have qq129 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq66 qq121 qq128 :); have qq130 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq30 qq129 (@Cash.Proof.both ℝ _ _ qq27 qq57 qq85 _ _ _
         (@Cash.Proof.cLeaf ℝ _ qq28 _ _ (@Eq.refl Bool true)) (@Cash.Proof.both ℝ _ qq23 qq21 qq82 qq81 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq22 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ qq20 _ _ (@Eq.refl Bool true))
         (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) :); (Cash.Proof.hfalse qq130 :)
       exact Classical.byContradiction qq131)

lemma Settle.above (p : Settle D x A) (i) :
    Settle D (fun n => exactBand (x n) i) (exactBand A i) := by
  unfold exactBand
  by_cases h : i=0
  · simpa [h] using p
  · simp only [if_neg h]
    exact ⟨fun n => shelf_ref (p.shelf n).large,tendsto_const_nhds,tendsto_const_nhds⟩

attribute [local instance] ratGal

lemma settle_bill (p : Settle D x A) (t f a) :
    Tendsto (fun n => payPairs t f (ideal K (x n) a)) atTop (𝓝 (payPairs t f (ideal K A a))) := by
  apply tendsto_finsetSum
  intro pair _
  apply Tendsto.const_mul
  exact ((settle_kernel K (p.above _) (p.above _) _ _).const_mul _).add
    ((settle_kernel ℚ (p.above _) (p.above _) _ _).const_mul _)

lemma settle_subseq (s : ∀ n, Shelf D (x n)) :
    ∃ (A : Band) (k : ℕ → ℕ), Shelf D A ∧ StrictMono k ∧ Settle D (x ∘ k) A := by
  have compact : IsCompact (Set.Icc D⁻¹ D ×ˢ Set.Icc D⁻¹ D) := isCompact_Icc.prod isCompact_Icc
  have sub (n) : ((x n).a,(x n).b) ∈ Set.Icc D⁻¹ D ×ˢ Set.Icc D⁻¹ D :=
    ⟨⟨(s n).lo,(x n).lt.le.trans (s n).hi⟩,⟨(s n).lo.trans (x n).lt.le,(s n).hi⟩⟩
  obtain ⟨⟨a,b⟩,⟨⟨al,_⟩,⟨_,br⟩⟩,k,hk,lim⟩ := compact.tendsto_subseq sub
  have l : Tendsto (fun n => (x (k n)).a) atTop (𝓝 a) := (continuous_fst.tendsto _).comp lim
  have r : Tendsto (fun n => (x (k n)).b) atTop (𝓝 b) := (continuous_snd.tendsto _).comp lim
  have gap : D⁻¹ ≤ b-a := ge_of_tendsto' (r.sub l) (fun n => (s _).gap)
  have ratio := le_of_tendsto_of_tendsto' r (l.const_mul 2) (fun n => (s _).ratio)
  have hd := (s 0).large
  change D⁻¹ ≤ a at al
  exact ⟨⟨a,b,by (set_option backward.isDefEq.respectTransparency false in
                  let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                  have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q3
                  have q5 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                  have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q4 q5
                  have q9 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q2 D) (@Cash.Proof.normAtom ℝ q2 D) (@Cash.Proof.normAtom ℝ q2 (D⁻¹))
                  have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                  have q11 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D⁻¹ 1 Cash.Proof.eps))
                  have q13 := fun (q8 : 0 < D⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q9 q10 q11) q8
                  let q15 := Cash.Proof.pre D 1 Cash.Proof.eps
                  have q16 := @Cash.Proof.cLeaf ℝ q2 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q16
                  have q18 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
                  have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q17 q18
                  have q21 := fun (q14 : D ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 q14
                  have q22 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 D))
                  have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                  have q25 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨10, 0, 0⟩) rfl) q24
                  have q26 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                  have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 10) q26
                  have q28 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                  have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q27 q28
                  have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q29 hd
                  have q31 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
                  have q32 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q25 q30 (Cash.Proof.right0 _ _ _ _ _ q26 q31)
                  have q33 := @Cash.Proof.cLeaf ℝ q2 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q35 := fun (q23 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)) => have q34 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q23 q32 q33 :); (Cash.Proof.hfalse q34 :)
                  have q36 := Or.resolve_right (Or.imp q13 q21 (And.left q22)) q35
                  have q37 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre D⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (D⁻¹)) q37
                  have q39 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre D⁻¹ 1 Cash.Proof.eps))
                  have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q38 q39
                  have q41 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q40 al
                  have q42 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                  have q43 := Cash.Proof.hadd _ _ _ _ _ q36 q41 (Cash.Proof.right0 _ _ _ _ _ q37 q42)
                  have q44 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q46 := fun (q1 : ¬0 < a) => have q7 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (Cash.Proof.negLT _ _ _ q1) :); have q45 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q43 q44 :); (Cash.Proof.hfalse q45 :)
                  exact Classical.byContradiction q46),by (set_option backward.isDefEq.respectTransparency false in
                                                           let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                           have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q3
                                                           have q5 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                                                           have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q4 q5
                                                           let q8 := Cash.Proof.pre D⁻¹ 1 Cash.Proof.eps
                                                           have q9 := @Cash.Proof.cLeaf ℝ q2 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (D⁻¹)) q9
                                                           have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q11
                                                           let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
                                                           have q14 := @Cash.Proof.ajs ℝ q2 q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                                           have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q12 q14
                                                           have q16 := @Cash.Proof.aj ℝ q2 q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                                                           have q17 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) (Cash.Proof.node q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8))
                                                           have q18 := Cash.Proof.normSub _ _ _ _ _ q15 q10 (Cash.Proof.left1 _ _ _ _ _ q16 q17)
                                                           have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 gap
                                                           have q21 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q2 D) (@Cash.Proof.normAtom ℝ q2 D) (@Cash.Proof.normAtom ℝ q2 (D⁻¹))
                                                           have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                           have q23 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
                                                           have q25 := fun (q20 : 0 < D⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q21 q22 q23) q20
                                                           let q27 := Cash.Proof.pre D 1 Cash.Proof.eps
                                                           have q28 := @Cash.Proof.cLeaf ℝ q2 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q28
                                                           have q30 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q27)
                                                           have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q29 q30
                                                           have q33 := fun (q26 : D ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q31 q26
                                                           have q34 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 D))
                                                           have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                           have q37 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨10, 0, 0⟩) rfl) q36
                                                           have q38 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                                           have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 10) q38
                                                           have q40 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q27) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                                                           have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q39 q40
                                                           have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q41 hd
                                                           have q43 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q27)
                                                           have q44 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q37 q42 (Cash.Proof.right0 _ _ _ _ _ q38 q43)
                                                           have q45 := @Cash.Proof.cLeaf ℝ q2 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q47 := fun (q35 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q27)) => have q46 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q35 q44 q45 :);
                                                             (Cash.Proof.hfalse q46 :)
                                                           have q48 := Or.resolve_right (Or.imp q25 q33 (And.left q34)) q47
                                                           have q49 := Cash.Proof.hadd _ _ _ _ _ q19 q48 (@Cash.Proof.left1 ℝ _ _ _ _ q13 _ (@Cash.Proof.left1 ℝ _ q13 _ _ _ q13 (@Cash.Proof.cLeaf ℝ _ q8 _ _ rfl) (@Cash.Proof.azr ℝ _ q13))
                                                             (@Cash.Proof.aj ℝ _ _ q13))
                                                           have q50 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                           have q51 := Cash.Proof.both _ _ _ _ _ _ _ q11 q50 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                           have q53 := fun (q1 : ¬a < b) => have q7 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 (Cash.Proof.negLT _ _ _ q1) :);
                                                             have q52 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q49 q51 :); (Cash.Proof.hfalse q52 :)
                                                           exact Classical.byContradiction q53)⟩,k,⟨hd,al,br,gap,ratio⟩,hk,⟨fun n => s _,l,r⟩⟩

lemma energy_nn {t : Finset ℝ} {L : ℝ} (g : Gaps L t) (f : ℝ → ℝ) :
    0 ≤ energyFee t f :=
  Finset.sum_nonneg (fun i hi => mul_nonneg (sq_nonneg _) (g.pos i hi).le)

variable {K}
variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}
    {ι : K →+* F} {m : ℕ} {H V : ℝ}

theorem Fade.project (h : Fade P ι) (low : 0 < m)
    (freq : ∃ᶠ w in atTop, ∃ (A : Band) (z : Batch P K), Shelf D A ∧ z.Cube w ∧
      z.Tagged ι A m ∧ d K * z.excess A m ≤ down K A m + H ∧ dev w z ≤ V) :
    ∃ A, Shadow K D A m H := by
  obtain ⟨w,wide,hw⟩ := exists_seq_forall_of_frequently freq
  choose x z shelf cube tag upper bounded using hw
  obtain ⟨A,k,s,hk,settle⟩ := settle_subseq shelf
  have hv := (dev_ge _ _).trans (bounded 0)
  refine ⟨A,s,low,?_⟩
  intro M η hm he
  obtain ⟨C,L,hc,hl,test⟩ := h D M η s.large hm he
  refine ⟨C*V,L,by (set_option backward.isDefEq.respectTransparency false in
                    let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                    have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                    have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps))
                    have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 C) q3 q4
                    have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 hc
                    have q7 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q7
                    have q9 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre V 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                    have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 V) q8 q9
                    have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 hv
                    have q12 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre V 1 Cash.Proof.eps))
                    have q13 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q11 (Cash.Proof.right0 _ _ _ _ _ q7 q12)
                    have q14 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre V 1 Cash.Proof.eps)
                    have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q14) rfl
                    have q16 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q6 q13 q15
                    have q17 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre C 1 (Cash.Proof.pre V 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ C V _ _ _ (@Cash.Proof.normAtom ℝ q2 C) (@Cash.Proof.normAtom ℝ q2 V) q15) q17
                    have q19 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre C 1 (Cash.Proof.pre V 1 Cash.Proof.eps)))
                    have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q18 q19
                    have q23 := fun (q1 : ¬0 ≤ C * V) => have q21 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 (Cash.Proof.negLE _ _ _ q1) :); have q22 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q16 q21 q17 :);
                      (Cash.Proof.hfalse q22 :)
                    exact Classical.byContradiction q23),hl,?_⟩
  intro t f g r amt a hue
  have dlim : Tendsto (fun n => down K (x (k n)) m) atTop (𝓝 (down K A m)) :=
    ((settle_kernel K settle settle 0 0).const_mul _).div_const _
  apply ge_of_tendsto ((((dlim.add_const H).add_const _).add
    (settle_bill K settle t f a)).add_const η)
  filter_upwards [(wide.comp hk.tendsto_atTop).eventually (test g r amt)] with n ok
  refine (ok _ (shelf (k n)) _ (cube _) (tag _) a hue).trans
    (add_le_add (add_le_add (add_le_add (upper _) ?_) le_rfl) le_rfl)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (bounded _) hc) (energy_nn g f)

omit [IsGalois ℚ K] in
lemma Fade.baseline (h : Fade P ι) (low : 0 < m) (hd : 10 ≤ D) :
    ∀ᶠ w in atTop, ∀ A (z : Batch P K), Shelf D A → z.Cube w → z.Tagged ι A m →
      -1 ≤ d K * z.excess A m := by
  obtain ⟨C,L,_,_,test⟩ := h D m 1 hd (Nat.cast_nonneg _) zero_lt_one
  have g : Gaps L ∅ := ⟨by simp,by simp⟩
  have amt : Amount m ∅ m (fun _ => m) := ⟨low,rfl,by simp,by simp⟩
  filter_upwards [test g (Or.inl (by simp)) amt] with w ok A z s cube tag
  have u := ok A s z cube tag (fun _ => 1) (fun _ _ => hue_one K)
  simpa [energyFee,payPairs,pairs, Finset.filter_singleton, ← neg_le_iff_add_nonneg] using u

set_option maxHeartbeats 4000000 in
theorem Fade.close [IsTotallyComplex K] (h : Fade P ι)
    (resolve : ∀ D A m H, Shadow K D A m H → 0 ≤ H) :
    Calibrated P ι := by
  intro m δ B ε low dp ep
  let D := max 10 (max δ⁻¹ (2*B))
  have hd : 10 ≤ D := le_max_left ..
  by_contra bad
  have fr := (not_eventually.mp bad).and_eventually (h.baseline low hd)
  let H := -(d K * ε)
  let V := ((m:ℝ)^2 * envelope K D / 2 + 1) / (d K * ε)
  have dg := d_pos K
  suffices sh : ∃ A, Shadow K D A m H by
    obtain ⟨A,k⟩ := sh
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _ _ _ _
     let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q3 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre ε 1 Cash.Proof.eps)
     have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 q3) rfl
     have q5 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) (@Cash.Proof.normAtom ℝ q2 ε) q4
     have q6 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (d K) 1 (Cash.Proof.pre ε 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q8 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q5 q6) q7 (@Cash.Proof.azr ℝ _ _)
     have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (resolve _ _ _ _ k)
     have q10 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 Cash.Proof.eps))
     have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) q7 q10
     have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 dg
     have q13 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
     have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ε) q7 q13
     have q15 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 ep
     have q16 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (d K) 1 (Cash.Proof.pre ε 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q17 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 (Cash.Proof.hmul _ _ _ _ _ q12 q15 q4) q16
     exact Classical.byContradiction (fun (q1 : ¬False) => Cash.Proof.hfalse q17))
  apply h.project low (V := V)
  apply fr.mono
  rintro w ⟨bad',base⟩
  push Not at bad'
  obtain ⟨A,lo,hi,ratio,gap,z,cube,tag,lt⟩ := bad'
  have s : Shelf D A := ⟨hd, by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                 have q3 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                 have q4 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨10, 0, 0⟩) rfl) q3
                                 have q5 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                 have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 10) q5
                                 have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                 have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 let q9 := max δ⁻¹ (2 * B)
                                 let q10 := max 10 q9
                                 let q11 := Cash.Proof.pre q10 1 Cash.Proof.eps
                                 let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                 have q13 := @Cash.Proof.ajs ℝ q2 q12 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                                 have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q10) q6 q13
                                 have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 hd
                                 have q16 := Cash.Proof.right0 _ _ _ _ _ q5 (@Cash.Proof.azl ℝ q2 q12)
                                 have q17 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q4 q15 q16
                                 let q18 := Cash.Proof.pre A.a 1 Cash.Proof.eps
                                 have q19 := @Cash.Proof.cLeaf ℝ q2 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 A.a) q19
                                 let q21 := q10⁻¹
                                 let q22 := Cash.Proof.pre q21 1 Cash.Proof.eps
                                 have q23 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q22) (Cash.Proof.leaf ⟨0, 1, 0⟩ q18)
                                 have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q21) q20 q23
                                 have q26 := @Cash.Proof.preL ℝ _ q10 Cash.Proof.eps q22 q22 1 (@Cash.Proof.epsL ℝ q2 q22)
                                 have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 (@Eq.refl Bool true)
                                 have q28 := @Cash.Proof.preR ℝ _ A.a q11 Cash.Proof.eps q11 1 (@Cash.Proof.epsR ℝ q2 q11)
                                 have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q28 (@Eq.refl Bool true)
                                 let q30 := Cash.Proof.pre q10 1 q22
                                 let q31 := Cash.Proof.pre A.a 1 q11
                                 let q32 := Cash.Proof.leaf ⟨0, 1, 0⟩ q31
                                 have q33 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) q32
                                 let q36 := Cash.Proof.pre δ 1 Cash.Proof.eps
                                 have q37 := @Cash.Proof.cLeaf ℝ q2 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 δ) q37
                                 have q39 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q36)
                                 have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q38 q39
                                 have q42 := fun (q35 : δ = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q40 q35
                                 have q44 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q2 δ) (@Cash.Proof.normAtom ℝ q2 δ) (@Cash.Proof.normAtom ℝ q2 (δ⁻¹))
                                 have q45 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre δ⁻¹ 1 Cash.Proof.eps)
                                 have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL δ _ _ _ 1 q45) rfl
                                 have q47 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 δ) q44 q46
                                 let q48 := Cash.Proof.pre δ 1 (Cash.Proof.pre δ⁻¹ 1 Cash.Proof.eps)
                                 have q49 := @Cash.Proof.cLeaf ℝ q2 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q47 q49) (@Cash.Proof.aj ℝ _ _ _)
                                 have q52 := fun (q43 : δ * δ⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q50 q43
                                 have q53 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 δ))
                                 have q55 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                 let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
                                 have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 δ) q55 (@Cash.Proof.azr ℝ q2 q56)
                                 have q58 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q57 dp
                                 have q59 := @Cash.Proof.cLeaf ℝ q2 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q61 := fun (q54 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q36)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q54 q58 q59)
                                 have q62 := Or.resolve_left (Or.imp q42 q52 (And.right (And.right q53))) q61
                                 have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                 have q64 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q48) rfl
                                 have q65 := Cash.Proof.mulL _ _ _ _ _ _ q63 q64 (@Cash.Proof.aj ℝ _ _ _)
                                 have q66 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ δ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q20 (@Cash.Proof.aj ℝ _ _ _)) q38
                                   (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))) gap
                                 let q67 := Cash.Proof.pre A.b 1 Cash.Proof.eps
                                 have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 q67) rfl
                                 have q69 := Cash.Proof.preL q10 _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q67)
                                 have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) q69 rfl
                                 let q71 := Cash.Proof.pre q10 1 q67
                                 have q72 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q67) (Cash.Proof.leaf ⟨1, 0, 9⟩ q71)
                                 have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (⟨0, 1, 9⟩) q28 rfl
                                 have q74 := Cash.Proof.preL q10 _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q36)
                                 have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (⟨0, 1, 9⟩) q74 rfl
                                 let q76 := Cash.Proof.pre q10 1 q36
                                 let q77 := Cash.Proof.leaf ⟨0, 1, 9⟩ q76
                                 let q78 := Cash.Proof.leaf ⟨0, 1, 9⟩ q31
                                 have q79 := Cash.Proof.mulR _ _ _ _ _ _ q75 q73 (@Cash.Proof.ajs ℝ q2 q77 q78)
                                 have q80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q36) rfl
                                 have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q18) rfl
                                 let q82 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
                                 have q83 := Cash.Proof.mulR _ _ _ _ _ _ q80 q81 (@Cash.Proof.aj ℝ q2 q56 q82)
                                 have q84 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q78 q56) (Cash.Proof.node q77 q82)
                                 have q85 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q56 q78) (@Cash.Proof.ajs ℝ q2 q82 q77) q84
                                 have q86 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q68 q70 q72) (Cash.Proof.mulL _ _ _ _ _ _ q83 q79 q85) (@Cash.Proof.aj ℝ _ _ _)
                                 have q87 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                 have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (@Cash.Proof.epsR ℝ q2 q11) rfl
                                 have q89 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 9⟩ q11)
                                 have q90 := Cash.Proof.hmul _ _ _ _ _ q15 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 9⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q87 q88 q89)
                                 have q91 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q90 q66 q86
                                 have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9⟩) (⟨10, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q31) (@Eq.refl Bool true)
                                 have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q36) rfl
                                 let q94 := Cash.Proof.leaf ⟨10, 0, 0⟩ q36
                                 let q95 := Cash.Proof.node q32 q94
                                 have q96 := @Cash.Proof.mulL ℝ _ q78 q56 (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) q32 q94 q95 q92 q93 (@Cash.Proof.aj ℝ q2 q32 q94)
                                 have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9⟩) (⟨10, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q76) (@Eq.refl Bool true)
                                 have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q18) rfl
                                 let q99 := Cash.Proof.leaf ⟨0, 1, 0⟩ q76
                                 let q100 := Cash.Proof.leaf ⟨10, 0, 0⟩ q18
                                 have q101 := Cash.Proof.mulL _ _ _ _ _ _ q97 q98 (@Cash.Proof.aj ℝ q2 q99 q100)
                                 let q102 := Cash.Proof.node q99 q100
                                 have q103 := Cash.Proof.mulL _ _ _ _ _ _ q96 q101 (@Cash.Proof.aj ℝ q2 q95 q102)
                                 have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q71) (@Eq.refl Bool true)
                                 have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q2 q67) rfl
                                 let q106 := Cash.Proof.leaf ⟨1, 0, 0⟩ q71
                                 let q107 := Cash.Proof.leaf ⟨0, 10, 0⟩ q67
                                 have q108 := Cash.Proof.mulL _ _ _ _ _ _ q104 q105 (@Cash.Proof.aj ℝ q2 q106 q107)
                                 let q109 := Cash.Proof.node q95 q102
                                 have q110 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q106 q107) q109
                                 have q111 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q91 (@Cash.Proof.hpos ℝ q2 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q108 q103 q110)
                                 have q112 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q62 q65) q111 (@Cash.Proof.right0 ℝ _ _ q109 _ _ _ (@Cash.Proof.right0 ℝ _ q106 q107 _ _ _ (@Cash.Proof.aj ℝ _ _ q106)
                                   (@Cash.Proof.aj ℝ _ _ q107)) (@Cash.Proof.aj ℝ _ _ q109))
                                 have q113 := And.left (@Cash.Rules.max_rule ℝ q2 (δ⁻¹) (2 * B))
                                 have q114 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre δ⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q115 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (δ⁻¹)) q114
                                 have q116 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q9) q115 (@Cash.Proof.ajs ℝ _ _ _)
                                 have q117 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q116 q113
                                 have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL δ _ _ _ 1 q45) rfl
                                 let q119 := Cash.Proof.pre q9 1 Cash.Proof.eps
                                 have q120 := Cash.Proof.preL δ _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q119)
                                 have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q120 (@Eq.refl Bool true)
                                 let q122 := Cash.Proof.pre δ 1 q119
                                 let q123 := Cash.Proof.leaf ⟨1, 0, 0⟩ q122
                                 have q124 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q48) q123
                                 have q125 := Cash.Proof.hmul _ _ _ _ _ q58 q117 (Cash.Proof.mulR _ _ _ _ _ _ q118 q121 q124)
                                 have q126 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q106
                                 have q127 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                 have q128 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q49 q127) q126
                                 let q129 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q106
                                 have q130 := Cash.Proof.right0 _ _ _ _ _ q128 (@Cash.Proof.aj ℝ q2 q129 q123)
                                 let q131 := Cash.Proof.node q129 q123
                                 have q132 := Cash.Proof.left0 _ _ _ _ _ q130 (@Cash.Proof.aj ℝ q2 q131 q107)
                                 have q133 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q131 q107) q109
                                 have q134 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q112 q125 (Cash.Proof.left0 _ _ _ _ _ q132 q133)
                                 have q135 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q18) rfl
                                 have q136 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 2) (@Cash.Proof.normAtom ℝ q2 A.a) q135
                                 have q137 := @Cash.Proof.cLeaf ℝ q2 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q138 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 A.b) q137
                                 have q139 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ q18) (Cash.Proof.leaf ⟨0, 1, 0⟩ q67)
                                 have q140 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q136 q138 q139) ratio
                                 have q141 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q18) rfl
                                 have q142 := @Cash.Proof.aj ℝ q2 q107 (Cash.Proof.leaf ⟨20, 0, 0⟩ q18)
                                 have q143 := Cash.Proof.hmul _ _ _ _ _ q140 (@Cash.Proof.hpos ℝ q2 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q105 q141 q142)
                                 have q145 := @Cash.Proof.cLeaf ℝ q2 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 let q146 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                 have q147 := @Cash.Proof.normNeg ℝ _ q10 q12 q146 (@Cash.Proof.normAtom ℝ q2 q10) q145
                                 have q148 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q147 (@Cash.Proof.azl ℝ q2 q146)
                                 have q150 := fun (q144 : q10 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q148 q144
                                 have q152 := @Cash.Proof.cLeaf ℝ q2 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q153 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q10) (@Cash.Proof.invOther ℝ _ q10 q10 q12 _ (@Cash.Proof.normAtom ℝ q2 q10) (@Cash.Proof.normAtom ℝ q2 q10)
                                   (@Cash.Proof.normAtom ℝ q2 q21)) q27
                                 let q154 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
                                 have q155 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q154
                                 have q156 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q153 q152) q155
                                 have q158 := fun (q151 : q10 * q10⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q156 q151
                                 have q159 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 q10))
                                 have q161 := @Cash.Proof.cLeaf ℝ q2 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q163 := fun (q160 : Cash.Proof.Holds Cash.Proof.Kind.eq q146) => have q162 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q160 q17 q161 :); (Cash.Proof.hfalse q162 :)
                                 have q164 := Or.resolve_left (Or.imp q150 q158 (And.right (And.right q159))) q163
                                 have q165 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q143 q164 (@Cash.Proof.left0 ℝ _ q107 _ _ _ _ (@Cash.Proof.right1 ℝ _ _ q154 q107 _ _ (@Cash.Proof.aj ℝ _ q107 q154) (@Cash.Proof.aj ℝ _ _ _))
                                   (@Cash.Proof.aj ℝ _ _ _))
                                 have q166 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q167 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q106 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q106 q166 (@Cash.Proof.azl ℝ q2 q106)
                                 let q168 := Cash.Proof.node q106 q123
                                 have q169 := @Cash.Proof.left0 ℝ _ q129 q123 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q106 q168 q167 (@Cash.Proof.aj ℝ q2 q106 q123)
                                 have q170 := @Cash.Proof.aLeaf ℝ q2 q67 (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) (⟨0, 20, 0⟩) rfl
                                 let q171 := Cash.Proof.leaf ⟨0, 20, 0⟩ q67
                                 let q172 := Cash.Proof.node q171 q154
                                 have q173 := @Cash.Proof.right0 ℝ _ q107 q154 q107 q171 q172 q170 (@Cash.Proof.aj ℝ q2 q171 q154)
                                 have q174 := Cash.Proof.both _ _ _ _ _ _ _ q169 q173 (@Cash.Proof.aj ℝ q2 q168 q172)
                                 have q175 := @Cash.Proof.aLeaf ℝ q2 q18 (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) (⟨30, 0, 0⟩) rfl
                                 let q176 := Cash.Proof.leaf ⟨30, 0, 0⟩ q18
                                 let q177 := Cash.Proof.node q99 q176
                                 have q178 := @Cash.Proof.left1 ℝ _ q99 q100 (Cash.Proof.leaf ⟨20, 0, 0⟩ q18) q176 q177 q175 (@Cash.Proof.aj ℝ q2 q99 q176)
                                 have q179 := Cash.Proof.left1 _ _ _ _ _ q178 (@Cash.Proof.aj ℝ q2 q95 q177)
                                 have q180 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q168 q172) (Cash.Proof.node q95 q177)
                                 have q181 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q134 q165 (Cash.Proof.both _ _ _ _ _ _ _ q174 q179 q180)
                                 have q182 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q67) rfl
                                 have q183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (⟨0, 1, 9⟩) q69 rfl
                                 let q184 := Cash.Proof.leaf ⟨0, 1, 9⟩ q71
                                 have q185 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q67) q184
                                 have q186 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q2 q18) rfl
                                 have q187 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨2, 0, 0⟩) (⟨1, 0, 4⟩) q28 rfl
                                 let q188 := Cash.Proof.leaf ⟨1, 0, 4⟩ q31
                                 have q189 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨0, 2, 0⟩ q18) q188
                                 have q190 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q184 (Cash.Proof.leaf ⟨1, 0, 0⟩ q67)) (Cash.Proof.node q188 (Cash.Proof.leaf ⟨0, 2, 0⟩ q18))
                                 have q191 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q182 q183 q185) (Cash.Proof.mulL _ _ _ _ _ _ q186 q187 q189) q190
                                 have q192 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q90 q140 q191
                                 have q193 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9⟩) (⟨10, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q71) rfl
                                 have q194 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q67) rfl
                                 let q195 := Cash.Proof.leaf ⟨0, 1, 0⟩ q71
                                 let q196 := Cash.Proof.leaf ⟨10, 0, 0⟩ q67
                                 have q197 := Cash.Proof.mulL _ _ _ _ _ _ q193 q194 (@Cash.Proof.aj ℝ q2 q195 q196)
                                 have q198 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 4⟩) (⟨10, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q31) rfl
                                 have q199 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨10, 0, 0⟩) (⟨0, 20, 0⟩) (@Cash.Proof.epsR ℝ q2 q18) rfl
                                 let q200 := Cash.Proof.leaf ⟨2, 0, 0⟩ q31
                                 let q201 := Cash.Proof.leaf ⟨0, 20, 0⟩ q18
                                 have q202 := Cash.Proof.mulL _ _ _ _ _ _ q198 q199 (@Cash.Proof.aj ℝ q2 q200 q201)
                                 have q203 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q195 q196) (Cash.Proof.node q200 q201)
                                 have q204 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q192 (@Cash.Proof.hpos ℝ q2 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q197 q202 q203)
                                 have q205 := And.left (And.right (@Cash.Rules.max_rule ℝ q2 10 q9))
                                 have q206 := @Cash.Proof.cLeaf ℝ q2 q119 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 let q207 := Cash.Proof.leaf ⟨0, 1, 0⟩ q119
                                 have q208 := @Cash.Proof.normNeg ℝ _ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q119) q207 (@Cash.Proof.normAtom ℝ q2 q9) q206
                                 have q209 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q10) q208 (@Cash.Proof.aj ℝ q2 q12 q207)
                                 have q210 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q209 q205
                                 have q211 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
                                 have q212 := @Cash.Proof.preR ℝ _ δ q119 Cash.Proof.eps q119 1 (@Cash.Proof.epsR ℝ q2 q119)
                                 have q213 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q212 (@Eq.refl Bool true)
                                 let q214 := Cash.Proof.leaf ⟨1, 0, 0⟩ q76
                                 let q215 := Cash.Proof.leaf ⟨0, 1, 0⟩ q122
                                 have q216 := Cash.Proof.mulL _ _ _ _ _ _ q211 q213 (@Cash.Proof.ajs ℝ q2 q214 q215)
                                 have q217 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q2 q36) rfl
                                 have q218 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q2 q18) rfl
                                 let q219 := Cash.Proof.leaf ⟨0, 10, 0⟩ q36
                                 let q220 := Cash.Proof.leaf ⟨0, 10, 0⟩ q18
                                 have q221 := Cash.Proof.mulL _ _ _ _ _ _ q217 q218 (@Cash.Proof.aj ℝ q2 q219 q220)
                                 have q222 := @Cash.Proof.aj ℝ q2 q196 (Cash.Proof.node q219 q220)
                                 have q223 := Cash.Proof.hmul _ _ _ _ _ q66 (@Cash.Proof.hpos ℝ q2 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q194 q221 q222)
                                 have q224 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q210 q58 q216) q223 (@Cash.Proof.both ℝ _ q215 q214 q196 _ _ _ _ (@Cash.Proof.aj ℝ _ q215 q196)
                                   (@Cash.Proof.right1 ℝ _ q219 q220 q214 _ _ (@Cash.Proof.aj ℝ _ q214 q220) (@Cash.Proof.aj ℝ _ q219 _)) (@Cash.Proof.aj ℝ _ _ _))
                                 have q225 := @Cash.Proof.aLeaf ℝ q2 q67 (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                                 let q226 := Cash.Proof.node q195 q215
                                 let q227 := Cash.Proof.leaf ⟨20, 0, 0⟩ q67
                                 have q228 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q195 q215) q225 (@Cash.Proof.aj ℝ q2 q226 q227)
                                 have q229 := @Cash.Proof.aLeaf ℝ q2 q18 (⟨0, 20, 0⟩) (⟨0, 10, 0⟩) (⟨0, 30, 0⟩) rfl
                                 let q230 := Cash.Proof.leaf ⟨0, 30, 0⟩ q18
                                 let q231 := Cash.Proof.node q214 q230
                                 have q232 := @Cash.Proof.right1 ℝ _ q214 q220 q201 q230 q231 q229 (@Cash.Proof.aj ℝ q2 q214 q230)
                                 let q233 := Cash.Proof.node q200 q219
                                 have q234 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q200 q219) q232 (@Cash.Proof.aj ℝ q2 q233 q231)
                                 have q235 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q226 q227) (Cash.Proof.node q233 q231)
                                 have q236 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q204 q224 (Cash.Proof.both _ _ _ _ _ _ _ q228 q234 q235)
                                 have q237 := @Cash.Proof.cLeaf ℝ q2 q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q238 := @Cash.Proof.cLeaf ℝ q2 q122 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q239 := @Cash.Proof.both ℝ _ q106 q123 q195 q215 Cash.Proof.z Cash.Proof.z Cash.Proof.z q237 q238 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                 have q240 := @Cash.Proof.cLeaf ℝ q2 q67 (⟨0, 20, 0⟩) (⟨20, 0, 0⟩) rfl
                                 have q241 := @Cash.Proof.left0 ℝ _ q171 q154 q227 Cash.Proof.z q154 q240 (@Cash.Proof.azl ℝ q2 q154)
                                 have q242 := @Cash.Proof.both ℝ _ q168 q172 q226 q227 Cash.Proof.z q154 q154 q239 q241 (@Cash.Proof.azl ℝ q2 q154)
                                 have q243 := @Cash.Proof.cLeaf ℝ q2 q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q244 := @Cash.Proof.cLeaf ℝ q2 q18 (⟨30, 0, 0⟩) (⟨0, 30, 0⟩) rfl
                                 have q245 := @Cash.Proof.both ℝ _ q99 q176 q214 q230 Cash.Proof.z Cash.Proof.z Cash.Proof.z q243 q244 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                 have q246 := @Cash.Proof.aLeaf ℝ q2 q31 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q247 := @Cash.Proof.cLeaf ℝ q2 q36 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                 let q248 := Cash.Proof.leaf ⟨1, 0, 0⟩ q31
                                 have q249 := Cash.Proof.both _ _ _ _ _ _ _ q246 q247 (@Cash.Proof.azr ℝ q2 q248)
                                 have q250 := Cash.Proof.both _ _ _ _ _ _ _ q249 q245 (@Cash.Proof.azr ℝ q2 q248)
                                 have q251 := Cash.Proof.both _ _ _ _ _ _ _ q242 q250 (@Cash.Proof.aj ℝ q2 q154 q248)
                                 have q252 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q181 q236 q251
                                 have q254 := fun (q1 : ¬D⁻¹ ≤ A.a) => have q25 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 (Cash.Proof.negLE _ _ _ q1) :); have q34 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q17 q25
                                   (Cash.Proof.mulR _ _ _ _ _ _ q27 q29 q33) :); have q253 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q34 q252 (@Cash.Proof.both ℝ _ _ q32 q154 q248 _ _ _ q152
                                   (@Cash.Proof.cLeaf ℝ _ q31 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q253 :)
                                 exact Classical.byContradiction q254), by (set_option backward.isDefEq.respectTransparency false in
                                                                            let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                            have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                            have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                            let q5 := max δ⁻¹ (2 * B)
                                                                            have q6 := And.left (And.right (@Cash.Rules.max_rule ℝ q2 10 q5))
                                                                            let q7 := max 10 q5
                                                                            let q8 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                                                            have q9 := @Cash.Proof.cLeaf ℝ q2 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 q5) q9
                                                                            let q11 := Cash.Proof.pre q7 1 Cash.Proof.eps
                                                                            have q12 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                                                                            have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q7) q10 q12
                                                                            have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 q6
                                                                            let q15 := Cash.Proof.pre A.a 1 Cash.Proof.eps
                                                                            have q16 := @Cash.Proof.cLeaf ℝ q2 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 A.a) q16
                                                                            let q18 := Cash.Proof.pre B 1 Cash.Proof.eps
                                                                            have q19 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
                                                                            have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 B) q17 q19
                                                                            have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 hi
                                                                            have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q18) rfl
                                                                            have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q15) rfl
                                                                            have q24 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ q18) (Cash.Proof.leaf ⟨0, 2, 0⟩ q15)
                                                                            have q25 := Cash.Proof.hmul _ _ _ _ _ q21 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q22 q23 q24)
                                                                            have q26 := @Cash.Proof.cLeaf ℝ q2 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have q27 := @Cash.Proof.normNeg ℝ _ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11) (@Cash.Proof.normAtom ℝ q2 q7) q26
                                                                            have q28 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre A.b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
                                                                            have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 A.b) q27 q28
                                                                            have q31 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q18) rfl
                                                                            have q32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 2) (@Cash.Proof.normAtom ℝ q2 B) q31
                                                                            have q33 := @Cash.Proof.cLeaf ℝ q2 q18 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                            have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q5) (Cash.Proof.normNeg _ _ _ q32 q33) (@Cash.Proof.ajs ℝ _ _ _)
                                                                            have q35 := And.right (@Cash.Rules.max_rule ℝ q2 (δ⁻¹) (2 * B))
                                                                            have q36 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q34 (And.left q35)
                                                                            have q39 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q15) rfl
                                                                            have q40 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 2) (@Cash.Proof.normAtom ℝ q2 A.a) q39
                                                                            have q41 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre A.b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 A.b) q41
                                                                            have q43 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ q15) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre A.b 1 Cash.Proof.eps))
                                                                            have q44 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q40 q42 q43) ratio
                                                                            have q47 := fun (q1 : ¬A.b ≤ D) => have q30 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 (Cash.Proof.negLE _ _ _ q1) :);
                                                                              have q37 := (Cash.Proof.hadd _ _ _ _ _ q30 q36 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                                              (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q38 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q25 q37
                                                                              (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q33 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                                              have q45 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q38 q44 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q41 (@Cash.Proof.azl ℝ _ _))
                                                                              (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q15 _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                                              have q46 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q14 q45 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q8 _ _ rfl) q26
                                                                              (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q46 :)
                                                                            exact Classical.byContradiction q47), by 
                                                                           (set_option backward.isDefEq.respectTransparency false in
                                                                            let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                            have q3 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                            have q4 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨10, 0, 0⟩) rfl) q3
                                                                            have q5 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                                                            have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 10) q5
                                                                            have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                            have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                            let q9 := max δ⁻¹ (2 * B)
                                                                            let q10 := max 10 q9
                                                                            let q11 := Cash.Proof.pre q10 1 Cash.Proof.eps
                                                                            let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                                                            have q13 := @Cash.Proof.ajs ℝ q2 q12 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                                                                            have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q10) q6 q13
                                                                            have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 hd
                                                                            have q16 := Cash.Proof.right0 _ _ _ _ _ q5 (@Cash.Proof.azl ℝ q2 q12)
                                                                            have q17 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q4 q15 q16
                                                                            let q18 := Cash.Proof.pre A.a 1 Cash.Proof.eps
                                                                            have q19 := @Cash.Proof.cLeaf ℝ q2 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            let q20 := Cash.Proof.pre A.b 1 Cash.Proof.eps
                                                                            have q21 := @Cash.Proof.cLeaf ℝ q2 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have q22 := Cash.Proof.both _ _ _ _ _ _ _ q19 q21 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                            have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                                              (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q22
                                                                            let q24 := q10⁻¹
                                                                            let q25 := Cash.Proof.pre q24 1 Cash.Proof.eps
                                                                            let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
                                                                            let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
                                                                            let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
                                                                            have q29 := @Cash.Proof.aj ℝ q2 q28 (Cash.Proof.node q27 q26)
                                                                            have q30 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q26 q27) q29
                                                                            have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q24) q23 q30
                                                                            have q33 := @Cash.Proof.preR ℝ _ A.b q11 Cash.Proof.eps q11 1 (@Cash.Proof.epsR ℝ q2 q11)
                                                                            have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q33 (@Eq.refl Bool true)
                                                                            have q35 := @Cash.Proof.preL ℝ _ q10 Cash.Proof.eps q25 q25 1 (@Cash.Proof.epsL ℝ q2 q25)
                                                                            have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 (@Eq.refl Bool true)
                                                                            let q37 := Cash.Proof.pre A.b 1 q11
                                                                            let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
                                                                            let q39 := Cash.Proof.pre q10 1 q25
                                                                            let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
                                                                            have q41 := Cash.Proof.mulR _ _ _ _ _ _ q34 q36 (@Cash.Proof.ajs ℝ q2 q38 q40)
                                                                            have q42 := Cash.Proof.preR A.a _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q11)
                                                                            have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 (@Eq.refl Bool true)
                                                                            let q44 := Cash.Proof.pre A.a 1 q11
                                                                            have q45 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) (Cash.Proof.node q40 q38)
                                                                            let q47 := Cash.Proof.pre δ 1 Cash.Proof.eps
                                                                            have q48 := @Cash.Proof.cLeaf ℝ q2 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have q49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 δ) q48
                                                                            have q50 := @Cash.Proof.cLeaf ℝ q2 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have q51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 A.a) q50
                                                                            let q52 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
                                                                            have q53 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) q52
                                                                            have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 A.b) q51 q53
                                                                            let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q47
                                                                            have q56 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q55 q52) (Cash.Proof.leaf ⟨1, 0, 0⟩ q20)
                                                                            have q57 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q52 q55) q56
                                                                            have q58 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q54 q49 q57) gap
                                                                            have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (⟨0, 1, 9⟩) q42 rfl
                                                                            have q60 := Cash.Proof.preL q10 _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q47)
                                                                            have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (⟨0, 1, 9⟩) q60 rfl
                                                                            let q62 := Cash.Proof.pre q10 1 q47
                                                                            let q63 := Cash.Proof.leaf ⟨0, 1, 9⟩ q62
                                                                            let q64 := Cash.Proof.leaf ⟨0, 1, 9⟩ q44
                                                                            have q65 := Cash.Proof.mulR _ _ _ _ _ _ q61 q59 (@Cash.Proof.ajs ℝ q2 q63 q64)
                                                                            have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q47) rfl
                                                                            have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q18) rfl
                                                                            let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q47
                                                                            have q69 := Cash.Proof.mulR _ _ _ _ _ _ q66 q67 (@Cash.Proof.aj ℝ q2 q68 q28)
                                                                            let q70 := Cash.Proof.node q68 q64
                                                                            let q71 := Cash.Proof.node q28 q63
                                                                            have q72 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q68 q64) (@Cash.Proof.aj ℝ q2 q28 q63) (@Cash.Proof.aj ℝ q2 q70 q71)
                                                                            have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 q20) rfl
                                                                            have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) q33 rfl
                                                                            let q75 := Cash.Proof.leaf ⟨1, 0, 9⟩ q37
                                                                            have q76 := Cash.Proof.mulL _ _ _ _ _ _ q73 q74 (@Cash.Proof.ajs ℝ q2 q27 q75)
                                                                            have q77 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q70 q71) (Cash.Proof.node q75 q27)
                                                                            have q78 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q69 q65 q72) q76 q77
                                                                            have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                            have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (@Cash.Proof.epsR ℝ q2 q11) rfl
                                                                            have q81 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 9⟩ q11)
                                                                            have q82 := Cash.Proof.hmul _ _ _ _ _ q15 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 9⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q79 q80 q81)
                                                                            have q83 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q82 q58 q78
                                                                            have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q47) rfl
                                                                            have q85 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9⟩) (⟨10, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q44) (@Eq.refl Bool true)
                                                                            let q86 := Cash.Proof.leaf ⟨10, 0, 0⟩ q47
                                                                            let q87 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
                                                                            have q88 := Cash.Proof.mulL _ _ _ _ _ _ q84 q85 (@Cash.Proof.aj ℝ q2 q86 q87)
                                                                            have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q18) rfl
                                                                            have q90 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9⟩) (⟨10, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q62) (@Eq.refl Bool true)
                                                                            let q91 := Cash.Proof.leaf ⟨10, 0, 0⟩ q18
                                                                            let q92 := Cash.Proof.leaf ⟨0, 1, 0⟩ q62
                                                                            have q93 := Cash.Proof.mulL _ _ _ _ _ _ q89 q90 (@Cash.Proof.aj ℝ q2 q91 q92)
                                                                            let q94 := Cash.Proof.node q86 q87
                                                                            let q95 := Cash.Proof.node q91 q92
                                                                            have q96 := Cash.Proof.mulL _ _ _ _ _ _ q88 q93 (@Cash.Proof.aj ℝ q2 q94 q95)
                                                                            have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q37) (@Eq.refl Bool true)
                                                                            have q98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q2 q20) rfl
                                                                            let q99 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
                                                                            have q100 := @Cash.Proof.aj ℝ q2 q99 (Cash.Proof.leaf ⟨0, 10, 0⟩ q20)
                                                                            let q101 := Cash.Proof.node q99 (Cash.Proof.leaf ⟨0, 10, 0⟩ q20)
                                                                            have q102 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q94 q95) q101
                                                                            have q103 := Cash.Proof.mulL _ _ _ _ _ _ q96 (Cash.Proof.mulL _ _ _ _ _ _ q97 q98 q100) q102
                                                                            have q104 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q83 (@Cash.Proof.hpos ℝ q2 (⟨10, 0, 0⟩) rfl) q103
                                                                            have q105 := And.left (And.right (@Cash.Rules.max_rule ℝ q2 10 q9))
                                                                            let q106 := Cash.Proof.pre q9 1 Cash.Proof.eps
                                                                            have q107 := @Cash.Proof.cLeaf ℝ q2 q106 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have q108 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 q9) q107
                                                                            have q109 := @Cash.Proof.aj ℝ q2 q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q106)
                                                                            have q110 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q10) q108 q109
                                                                            have q111 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q110 q105
                                                                            have q112 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                            have q113 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 δ) q112 (@Cash.Proof.azr ℝ q2 q68)
                                                                            have q114 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q113 dp
                                                                            have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
                                                                            have q116 := @Cash.Proof.preR ℝ _ δ q106 Cash.Proof.eps q106 1 (@Cash.Proof.epsR ℝ q2 q106)
                                                                            have q117 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q116 (@Eq.refl Bool true)
                                                                            let q118 := Cash.Proof.leaf ⟨1, 0, 0⟩ q62
                                                                            let q119 := Cash.Proof.pre δ 1 q106
                                                                            let q120 := Cash.Proof.leaf ⟨0, 1, 0⟩ q119
                                                                            have q121 := Cash.Proof.mulL _ _ _ _ _ _ q115 q117 (@Cash.Proof.aj ℝ q2 q118 q120)
                                                                            have q122 := @Cash.Proof.cLeaf ℝ q2 q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have q123 := @Cash.Proof.left1 ℝ _ q91 q92 q118 Cash.Proof.z q91 q122 (@Cash.Proof.azr ℝ q2 q91)
                                                                            have q124 := @Cash.Proof.left1 ℝ _ q94 q95 q118 q91 (Cash.Proof.node q94 q91) q123 (@Cash.Proof.aj ℝ q2 q94 q91)
                                                                            have q125 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q94 q91) (Cash.Proof.node q120 q101)
                                                                            have q126 := Cash.Proof.both _ _ _ _ _ _ _ q124 (@Cash.Proof.ajs ℝ q2 q101 q120) q125
                                                                            have q127 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q104 (Cash.Proof.hmul _ _ _ _ _ q111 q114 q121) q126
                                                                            have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q20) rfl
                                                                            have q129 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q2 q47) rfl
                                                                            have q130 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q2 q18) rfl
                                                                            let q131 := Cash.Proof.leaf ⟨0, 10, 0⟩ q47
                                                                            let q132 := Cash.Proof.leaf ⟨0, 10, 0⟩ q18
                                                                            have q133 := Cash.Proof.mulL _ _ _ _ _ _ q129 q130 (@Cash.Proof.aj ℝ q2 q131 q132)
                                                                            let q134 := Cash.Proof.node q131 q132
                                                                            let q135 := Cash.Proof.leaf ⟨10, 0, 0⟩ q20
                                                                            have q136 := Cash.Proof.mulL _ _ _ _ _ _ q133 q128 (@Cash.Proof.aj ℝ q2 q134 q135)
                                                                            have q137 := Cash.Proof.hmul _ _ _ _ _ q58 (@Cash.Proof.hpos ℝ q2 (⟨10, 0, 0⟩) rfl) q136
                                                                            have q138 := And.left (@Cash.Rules.max_rule ℝ q2 (δ⁻¹) (2 * B))
                                                                            have q139 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre δ⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have q140 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (δ⁻¹)) q139
                                                                            have q141 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q9) q140 (@Cash.Proof.ajs ℝ _ _ _)
                                                                            have q142 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q141 q138
                                                                            have q143 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre δ⁻¹ 1 Cash.Proof.eps)
                                                                            have q144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL δ _ _ _ 1 q143) rfl
                                                                            have q145 := @Cash.Proof.preL ℝ _ δ Cash.Proof.eps q106 q106 1 (@Cash.Proof.epsL ℝ q2 q106)
                                                                            have q146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q145 (@Eq.refl Bool true)
                                                                            let q147 := Cash.Proof.pre δ 1 (Cash.Proof.pre δ⁻¹ 1 Cash.Proof.eps)
                                                                            let q148 := Cash.Proof.leaf ⟨0, 1, 0⟩ q147
                                                                            let q149 := Cash.Proof.leaf ⟨1, 0, 0⟩ q119
                                                                            have q150 := Cash.Proof.mulR _ _ _ _ _ _ q144 q146 (@Cash.Proof.ajs ℝ q2 q148 q149)
                                                                            have q151 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q137 (Cash.Proof.hmul _ _ _ _ _ q114 q142 q150) (@Cash.Proof.left1 ℝ _ q134 q135 _ _ _
                                                                              (@Cash.Proof.ajs ℝ _ q135 _) (@Cash.Proof.aj ℝ _ q134 _))
                                                                            have q153 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q49 (@Cash.Proof.azl ℝ q2 q55)
                                                                            have q155 := fun (q152 : δ = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q153 q152
                                                                            have q157 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q148
                                                                            have q158 := @Cash.Proof.cLeaf ℝ q2 q147 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have q159 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q2 δ) (@Cash.Proof.normAtom ℝ q2 δ) (@Cash.Proof.normAtom ℝ q2 (δ⁻¹))
                                                                            have q160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL δ _ _ _ 1 q143) rfl
                                                                            have q161 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 δ) q159 q160
                                                                            have q162 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q161 q158) q157
                                                                            have q164 := fun (q156 : δ * δ⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q162 q156
                                                                            have q165 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 δ))
                                                                            have q167 := @Cash.Proof.cLeaf ℝ q2 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have q169 := fun (q166 : Cash.Proof.Holds Cash.Proof.Kind.eq q55) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q166 q114 q167)
                                                                            have q170 := Or.resolve_left (Or.imp q155 q164 (And.right (And.right q165))) q169
                                                                            have q171 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                                            have q172 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q147) rfl
                                                                            have q173 := Cash.Proof.mulL _ _ _ _ _ _ q171 q172 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have q174 := @Cash.Proof.ajs ℝ q2 q134 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                            have q175 := @Cash.Proof.cLeaf ℝ q2 q147 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have q176 := @Cash.Proof.left1 ℝ _ q149 q148 (Cash.Proof.leaf ⟨1, 0, 0⟩ q147) Cash.Proof.z q149 q175 (@Cash.Proof.azr ℝ q2 q149)
                                                                            have q177 := Cash.Proof.left0 _ _ _ _ _ q176 (@Cash.Proof.aj ℝ q2 q149 q135)
                                                                            have q178 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q134) (Cash.Proof.node q149 q135)
                                                                            have q179 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q151 (Cash.Proof.heqMul _ _ _ q170 q173) (Cash.Proof.both _ _ _ _ _ _ _ q174 q177 q178)
                                                                            have q181 := @Cash.Proof.cLeaf ℝ q2 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            let q182 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                                                            have q183 := @Cash.Proof.normNeg ℝ _ q10 q12 q182 (@Cash.Proof.normAtom ℝ q2 q10) q181
                                                                            have q184 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q183 (@Cash.Proof.azl ℝ q2 q182)
                                                                            have q186 := fun (q180 : q10 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q184 q180
                                                                            have q188 := @Cash.Proof.cLeaf ℝ q2 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have q189 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q10) (@Cash.Proof.normAtom ℝ q2 q10) (@Cash.Proof.normAtom ℝ q2 q24)
                                                                            have q190 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q10) q189 q36
                                                                            let q191 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
                                                                            have q192 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q191
                                                                            have q193 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q190 q188) q192
                                                                            have q195 := fun (q187 : q10 * q10⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q193 q187
                                                                            have q196 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 q10))
                                                                            have q198 := @Cash.Proof.cLeaf ℝ q2 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have q200 := fun (q197 : Cash.Proof.Holds Cash.Proof.Kind.eq q182) => have q199 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q197 q17 q198 :);
                                                                              (Cash.Proof.hfalse q199 :)
                                                                            have q201 := Or.resolve_left (Or.imp q186 q195 (And.right (And.right q196))) q200
                                                                            have q202 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q179 q201 (@Cash.Proof.both ℝ _ _ _ _ q191 q134 _ _ (@Cash.Proof.left0 ℝ _ _ q134 _ _ q134
                                                                              (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q134)) (@Cash.Proof.left1 ℝ _ q149 q135 q191 _ _ (@Cash.Proof.ajs ℝ _ q135 q191)
                                                                              (@Cash.Proof.aj ℝ _ q149 _)) (@Cash.Proof.aj ℝ _ q134 _))
                                                                            have q203 := @Cash.Proof.cLeaf ℝ q2 q47 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                                                            have q204 := @Cash.Proof.left0 ℝ _ q86 q87 q131 Cash.Proof.z q87 q203 (@Cash.Proof.azl ℝ q2 q87)
                                                                            have q205 := @Cash.Proof.cLeaf ℝ q2 q18 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                                                            have q206 := @Cash.Proof.both ℝ _ q94 q91 q131 q132 q87 Cash.Proof.z q87 q204 q205 (@Cash.Proof.azr ℝ q2 q87)
                                                                            have q207 := @Cash.Proof.cLeaf ℝ q2 q119 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have q208 := @Cash.Proof.cLeaf ℝ q2 q20 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                                                            let q209 := Cash.Proof.node q191 q99
                                                                            have q210 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q99 q191) q208 (@Cash.Proof.azr ℝ q2 q209)
                                                                            have q211 := Cash.Proof.both _ _ _ _ _ _ _ q207 q210 (@Cash.Proof.azl ℝ q2 q209)
                                                                            have q212 := Cash.Proof.both _ _ _ _ _ _ _ q206 q211 (@Cash.Proof.aj ℝ q2 q87 q209)
                                                                            have q213 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q127 q202 q212
                                                                            have q215 := fun (q1 : ¬D⁻¹ ≤ A.b - A.a) => have q32 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q31 (Cash.Proof.negLE _ _ _ q1) :);
                                                                              have q46 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q17 q32 (Cash.Proof.mulR _ _ _ _ _ _ q43 q41 q45) :);
                                                                              have q214 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q46 q213 (@Cash.Proof.both ℝ _ _ _ q87 q209 _ _ _ (@Cash.Proof.cLeaf ℝ _ q44 _ _
                                                                              (@Eq.refl Bool true)) (@Cash.Proof.both ℝ _ q40 q38 q191 q99 _ _ _ q188 (@Cash.Proof.cLeaf ℝ _ q37 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z))
                                                                              (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q214 :)
                                                                            exact Classical.byContradiction q215), ratio⟩
  change z.excess A m < _ - ε * dev w z at lt
  have lim : d K * z.excess A m ≤ down K A m - d K * ε * dev w z := by
    rw [down,diagonal K A ratio]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _ qi3 qi4 _
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := Nat.cast m ^ 2 * (2 * d K * Band.target A K)
     let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q6 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 Cash.Proof.eps))
     have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (d K)) q5 q6
     have q8 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 dg
     have q9 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast m))
     have q10 := Cash.Proof.preB (Nat.cast m) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
     have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
     let q12 := Cash.Proof.pre (Band.target A K) 1 Cash.Proof.eps
     have q13 := Cash.Proof.preL (Nat.cast m) _ _ _ 2 (@Cash.Proof.epsL ℝ q4 q12)
     have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
     have q15 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q9 q11) (@Cash.Proof.normAtom ℝ q4 (Band.target A K)) q14
     let q16 := Cash.Proof.pre (dev w z) 1 Cash.Proof.eps
     have q17 := Cash.Proof.preL ε _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q16)
     have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
     have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ε) (@Cash.Proof.normAtom ℝ q4 (dev w z)) q18
     let q20 := Cash.Proof.pre ε 1 q16
     have q21 := @Cash.Proof.cLeaf ℝ q4 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q22 := Cash.Proof.normSub _ _ _ _ _ q15 (Cash.Proof.normNeg _ _ _ q19 q21) (@Cash.Proof.aj ℝ _ _ _)
     let q23 := Cash.Proof.pre (Batch.excess z A m) 1 Cash.Proof.eps
     have q24 := @Cash.Proof.cLeaf ℝ q4 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Batch.excess z A m)) q24
     let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast m) 2 q12)
     let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
     have q28 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q27 q26) (Cash.Proof.leaf ⟨0, 1, 0⟩ q20)
     have q29 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q26 q27) q28
     have q30 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q22 q25 q29) lt
     have q31 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q23)
     have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q31 rfl
     have q33 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q12)
     have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (Nat.cast m) _ _ _ 2 q33) (@Eq.refl Bool true)
     let q35 := Cash.Proof.pre (d K) 1 q23
     let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ q35
     let q37 := Cash.Proof.pre (Nat.cast m) 2 (Cash.Proof.pre (d K) 1 q12)
     let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
     have q39 := Cash.Proof.mulR _ _ _ _ _ _ q32 q34 (@Cash.Proof.ajs ℝ q4 q36 q38)
     have q40 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q20)
     have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q40 rfl
     let q42 := Cash.Proof.pre (d K) 1 q20
     let q43 := Cash.Proof.leaf ⟨0, 1, 0⟩ q42
     have q44 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q38 q36) q43
     have q45 := Cash.Proof.hmul _ _ _ _ _ q8 q30 (Cash.Proof.mulR _ _ _ _ _ _ q39 q41 q44)
     have q46 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (d K) 1 Cash.Proof.eps)
     have q47 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q46 rfl
     have q48 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 (d K)) q47
     have q49 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q33 rfl
     have q50 := Cash.Proof.normMul _ _ _ _ _ q48 (@Cash.Proof.normAtom ℝ q4 (Band.target A K)) q49
     have q51 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (d K) 1 q12)
     have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL (Nat.cast m) _ _ _ 2 q51) (@Eq.refl Bool true)
     have q53 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q9 q11) q50 q52
     have q54 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q55 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q54
     have q56 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q37) (@Eq.refl Bool true)
     have q57 := @Cash.Proof.normMul ℝ _ q3 ((2)⁻¹) (Cash.Proof.leaf ⟨2, 0, 0⟩ q37) (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q38 q53 q55 q56
     have q58 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre ε 1 Cash.Proof.eps)
     have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 q58) rfl
     have q60 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (d K)) (@Cash.Proof.normAtom ℝ q4 ε) q59
     have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 q17) rfl
     let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ q42
     have q63 := @Cash.Proof.normMul ℝ _ (d K * ε) (dev w z) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 (Cash.Proof.pre ε 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) q62 q60 (@Cash.Proof.normAtom ℝ q4 (dev w z)) q61
     have q64 := @Cash.Proof.cLeaf ℝ q4 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q65 := @Cash.Proof.normNeg ℝ _ (d K * ε * dev w z) q62 q43 q63 q64
     have q66 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 q3 2) q57) q65 (@Cash.Proof.aj ℝ q4 q38 q43)
     have q67 := @Cash.Proof.cLeaf ℝ q4 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q68 := @Cash.Proof.cLeaf ℝ q4 q42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q69 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
     have q70 := @Cash.Proof.both ℝ _ q38 q43 q69 q62 Cash.Proof.z Cash.Proof.z Cash.Proof.z q67 q68 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
     let q72 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
     have q73 := @Cash.Proof.normMul ℝ _ (d K) (Batch.excess z A m) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q23) q72 (@Cash.Proof.normAtom ℝ q4 (d K)) (@Cash.Proof.normAtom ℝ q4
       (Batch.excess z A m)) q71
     have q74 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q69 q72) q62
     have q75 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q72 q69) q74
     have q76 := Cash.Proof.normSub _ _ _ _ _ q73 (Cash.Proof.normNeg _ _ _ q66 q70) q75
     have q79 := fun (q1 : ¬d K * Batch.excess z A m ≤ q3 / 2 - d K * ε * dev w z) => have q77 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q76 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q78 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q45 q77 (@Cash.Proof.both ℝ _ _ q43 _ q62 _ _ _ (@Cash.Proof.both ℝ _ q38 q36 q69 q72 _ _ _ q67 (@Cash.Proof.cLeaf ℝ _ q35 _ _ (@Eq.refl Bool true))
       (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) q68 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q78 :)
     exact Classical.byContradiction q79)
  exact ⟨A,z,s,cube,tag,by (set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1 qi2 _ qi3 qi4 _
                            let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                            have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                            have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 Cash.Proof.eps))
                            have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) q3 q4
                            have q6 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 dg
                            have q7 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
                            have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ε) q3 q7
                            have q9 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q8 ep
                            have q10 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre ε 1 Cash.Proof.eps)
                            have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 q10) rfl
                            have q12 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q12
                            let q14 := Cash.Proof.pre (dev w z) 1 Cash.Proof.eps
                            have q15 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                            have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (dev w z)) q13 q15
                            have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 (@dev_ge _ _ _ qi4 _ qi2 S P w z)
                            let q18 := Cash.Proof.pre (d K) 1 (Cash.Proof.pre ε 1 Cash.Proof.eps)
                            have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q18) rfl
                            have q20 := Cash.Proof.preL ε _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q14)
                            have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 q20) rfl
                            have q22 := Cash.Proof.mulR _ _ _ _ _ _ q19 q21 (@Cash.Proof.aj ℝ _ _ _)
                            have q23 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q6 q9 q11) q17 q22
                            have q24 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Batch.excess z A m) 1 Cash.Proof.eps)
                            have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 q24) rfl
                            have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) (@Cash.Proof.normAtom ℝ q2 (Batch.excess z A m)) q25
                            have q27 := @Cash.Proof.cLeaf ℝ q2 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ ε _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) (@Cash.Proof.normAtom ℝ q2 ε) q11) q27
                            let q29 := Cash.Proof.pre (down K A m) 1 Cash.Proof.eps
                            let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
                            have q31 := @Cash.Proof.ajs ℝ q2 q30 (Cash.Proof.leaf ⟨0, 1, 0⟩ q18)
                            have q32 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (down K A m)) q28 q31
                            have q33 := @Cash.Proof.cLeaf ℝ q2 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q34 := @Cash.Proof.cLeaf ℝ q2 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q35 := Cash.Proof.both _ _ _ _ _ _ _ q33 q34 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                            have q36 := Cash.Proof.normSub _ _ _ _ _ q26 (Cash.Proof.normNeg _ _ _ q32 q35) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                            have q38 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ ε _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) (@Cash.Proof.normAtom ℝ q2 ε) q11) (@Cash.Proof.normAtom ℝ q2 (dev w z)) q21
                            let q39 := Cash.Proof.pre (d K) 1 (Cash.Proof.pre ε 1 q14)
                            have q40 := @Cash.Proof.cLeaf ℝ q2 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            let q41 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
                            have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (down K A m)) (Cash.Proof.normNeg _ _ _ q38 q40) (@Cash.Proof.ajs ℝ q2 q30 q41)
                            let q43 := Cash.Proof.pre (d K) 1 (Cash.Proof.pre (Batch.excess z A m) 1 Cash.Proof.eps)
                            have q44 := @Cash.Proof.cLeaf ℝ q2 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            let q45 := Cash.Proof.leaf ⟨0, 1, 0⟩ q43
                            have q46 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q41 q45) q30
                            have q47 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q41 q45) q46
                            have q48 := Cash.Proof.normSub _ _ _ _ _ q42 (Cash.Proof.normNeg _ _ _ q26 q44) q47
                            have q49 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q48 lim
                            have q50 := @Cash.Proof.cLeaf ℝ q2 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q51 := @Cash.Proof.right1 ℝ _ q41 q45 (Cash.Proof.leaf ⟨1, 0, 0⟩ q43) Cash.Proof.z q41 q44 (@Cash.Proof.azr ℝ q2 q41)
                            have q52 := Cash.Proof.both _ _ _ _ _ _ _ q51 q50 (@Cash.Proof.azr ℝ q2 q41)
                            have q53 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) q41
                            have q56 := fun (q1 : ¬d K * Batch.excess z A m ≤ down K A m + H) => have q37 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q36 (Cash.Proof.negLE _ _ _ q1) :); have q54 := (Cash.Proof.hadd _ _ _ _ _ q37 q49
                              (Cash.Proof.left1 _ _ _ _ _ q52 q53) :); have q55 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q23 q54 (@Cash.Proof.both ℝ _ _ _ _ q41 _ _ _ q33 q40 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :);
                              (Cash.Proof.hfalse q55 :)
                            exact Classical.byContradiction q56),
    (le_div_iff₀ (mul_pos dg ep)).mpr (by (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1 qi2 qi3 qi4 qi5 _
                                           let q2 := dev w z
                                           have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                           have q5 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Batch.excess z A m) 1 Cash.Proof.eps)
                                           have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 q5) rfl
                                           have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (d K)) (@Cash.Proof.normAtom ℝ q4 (Batch.excess z A m)) q6
                                           have q8 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q4) q8
                                           have q10 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q11 := Cash.Proof.normSub _ _ _ _ _ q7 (Cash.Proof.normNeg _ _ _ q9 q10) (@Cash.Proof.ajs ℝ _ _ _)
                                           have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 (base _ _ s cube tag)
                                           let q13 := down K A m
                                           have q14 := And.left (And.right (@Cash.Rules.abs_rule ℝ q4 q13))
                                           let q15 := Cash.Proof.pre q13 1 Cash.Proof.eps
                                           have q16 := @Cash.Proof.cLeaf ℝ q4 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q13) q16
                                           let q18 := Cash.Proof.pre |q13| 1 Cash.Proof.eps
                                           have q19 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
                                           have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q13|)) q17 q19
                                           have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 q14
                                           have q22 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre ε 1 Cash.Proof.eps)
                                           have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 q22) rfl
                                           have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (d K)) (@Cash.Proof.normAtom ℝ q4 ε) q23
                                           let q25 := Cash.Proof.pre (d K) 1 (Cash.Proof.pre ε 1 Cash.Proof.eps)
                                           have q26 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q25)
                                           have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
                                           have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q24 q27
                                           have q29 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast m))
                                           have q30 := Cash.Proof.preB (Nat.cast m) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                           have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
                                           have q32 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                           let q33 := envelope K (max 10 (max δ⁻¹ (2 * B)))
                                           let q34 := Cash.Proof.pre q33 1 Cash.Proof.eps
                                           have q35 := Cash.Proof.preL (Nat.cast m) _ _ _ 2 (@Cash.Proof.epsL ℝ q4 q34)
                                           have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 (@Eq.refl Bool true)
                                           have q37 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q29 q31) (@Cash.Proof.normAtom ℝ q4 q33) q36
                                           have q38 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                           have q39 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q38
                                           let q40 := Cash.Proof.pre (Nat.cast m) 2 q34
                                           have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q40) (@Eq.refl Bool true)
                                           have q42 := Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) (Cash.Proof.normMul _ _ _ _ _ q37 q39 q41)
                                           have q43 := Cash.Proof.normAdd _ _ _ _ _ q42 (@Cash.Proof.normOne ℝ q4) (@Cash.Proof.ajs ℝ _ _ _)
                                           have q44 := @Cash.Proof.cLeaf ℝ q4 q40 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                           let q45 := Cash.Proof.leaf ⟨1, 0, 1⟩ q40
                                           have q46 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q45 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                             ⟨0, 1, 1⟩ q40) Cash.Proof.z Cash.Proof.z Cash.Proof.z q8 q44 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                           have q47 := Cash.Proof.normSub _ _ _ _ _ q28 (Cash.Proof.normNeg _ _ _ q43 q46) (@Cash.Proof.ajs ℝ _ _ _)
                                           have q49 := @Cash.Proof.cLeaf ℝ q4 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q13|)) q49
                                           have q51 := @Cash.Proof.aj ℝ q4 q45 (Cash.Proof.leaf ⟨0, 1, 0⟩ q18)
                                           have q52 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q42 q50 q51) (@down_bound _ _ _ _ qi2 qi3 s m)
                                           let q54 := Cash.Proof.pre q2 1 q25
                                           let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ q54
                                           have q56 := Cash.Proof.right0 _ _ _ _ _ q49 (@Cash.Proof.azl ℝ q4 q55)
                                           have q57 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q55
                                           have q58 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q55) (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
                                           have q59 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q56 q57) q58
                                           have q61 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q25)
                                           have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
                                           have q63 := @Cash.Proof.normMul ℝ _ (d K * ε) q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q25) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) q55 q24 (@Cash.Proof.normAtom ℝ q4 q2) q62
                                           have q64 := @Cash.Proof.cLeaf ℝ q4 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           let q65 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
                                           have q66 := @Cash.Proof.normNeg ℝ _ (d K * ε * q2) q55 q65 q63 q64
                                           have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q13) q66 (@Cash.Proof.ajs ℝ _ _ q65)
                                           let q68 := Cash.Proof.pre (d K) 1 (Cash.Proof.pre (Batch.excess z A m) 1 Cash.Proof.eps)
                                           have q69 := @Cash.Proof.cLeaf ℝ q4 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           let q70 := Cash.Proof.leaf ⟨0, 1, 0⟩ q68
                                           let q71 := Cash.Proof.node q65 q70
                                           have q72 := @Cash.Proof.aj ℝ q4 q71 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
                                           have q73 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q65 q70) q72
                                           have q74 := Cash.Proof.normSub _ _ _ _ _ q67 (Cash.Proof.normNeg _ _ _ q7 q69) q73
                                           have q75 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q74 lim
                                           have q76 := @Cash.Proof.cLeaf ℝ q4 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q77 := @Cash.Proof.right0 ℝ _ q65 q70 q55 Cash.Proof.z q70 q64 (@Cash.Proof.azl ℝ q4 q70)
                                           have q78 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q70
                                           let q79 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q70
                                           have q80 := @Cash.Proof.left1 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q55 q71 q70 q79 q77 q78
                                           have q81 := Cash.Proof.both _ _ _ _ _ _ _ q80 q76 (@Cash.Proof.azr ℝ q4 q79)
                                           have q84 := fun (q1 : ¬q2 * (d K * ε) ≤ Nat.cast m ^ 2 * envelope K D / 2 + 1) => have q48 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q47 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                             have q53 := (Cash.Proof.hadd _ _ _ _ _ q48 q52 (@Cash.Proof.both ℝ _ _ _ q45 _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q45 _ _ (@Cash.Proof.cLeaf ℝ _ q40 _ _ (@Eq.refl Bool true))
                                             (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q60 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q21 q53 q59 :);
                                             have q82 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q60 q75 q81 :); have q83 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q12 q82 (@Cash.Proof.both ℝ _ _ _ _ q70 _ _ _ q8 q69
                                             (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q83 :)
                                           exact Classical.byContradiction q84))⟩

lemma shelf_high {i : ℝ} (hi : 2 ≤ i) (h : Close A i) :
    Shelf (10 * exp i) (shift A i) := by
  have ep : 1 ≤ exp i := one_le_exp_iff.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                 have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                 have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 2) q3
                                                 have q5 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                                 have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 i) q4 q5
                                                 have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 hi
                                                 have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                 have q9 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q8
                                                 have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre i 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 i) q10
                                                 have q12 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps))
                                                 have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q11 q12
                                                 have q15 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps))
                                                 have q17 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 have q18 := Cash.Proof.both _ _ _ _ _ _ _ q17 q10 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                 have q20 := fun (q1 : ¬0 ≤ i) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (Cash.Proof.negLE _ _ _ q1) :);
                                                   have q16 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q9 q14 q15 :); have q19 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q16 q18 :); (Cash.Proof.hfalse q19 :)
                                                 exact Classical.byContradiction q20))
  have s := h.shelf hi (le_refl 10)
  refine ⟨by (set_option backward.isDefEq.respectTransparency false in
              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
              let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
              let q4 := Cash.Proof.pre (rexp i) 1 Cash.Proof.eps
              have q5 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q4) rfl
              have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 10) (@Cash.Proof.normAtom ℝ q3 (rexp i)) q5
              have q7 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
              have q8 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 10, 0⟩ q4)
              have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 10) (Cash.Proof.normNeg _ _ _ q6 q7) q8
              have q11 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
              have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q11
              have q13 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
              have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp i)) q12 q13
              have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 ep
              have q16 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
              have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
              have q18 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨10, 0, 0⟩ q4)
              have q19 := Cash.Proof.hmul _ _ _ _ _ q15 (@Cash.Proof.hpos ℝ q3 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q16 q17 q18)
              have q20 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
              have q21 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
              have q22 := Cash.Proof.both _ _ _ _ _ _ _ q20 q21 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
              have q24 := fun (q1 : ¬10 ≤ 10 * rexp i) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 (Cash.Proof.negLE _ _ _ q1) :); have q23 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q10 q19 q22 :);
                (Cash.Proof.hfalse q23 :)
              exact Classical.byContradiction q24), ?_, ?_, ?_, s.shift_ratio i⟩
  · rw [shift_a]; (set_option backward.isDefEq.respectTransparency false in
                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                   let q3 := 10 * rexp i
                   let q4 := q3⁻¹
                   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                   have q6 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q6
                   let q8 := Cash.Proof.pre (rexp i) 1 Cash.Proof.eps
                   have q9 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp i)) q7 q9
                   have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 ep
                   have q12 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
                   have q13 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) q11 (Cash.Proof.right0 _ _ _ _ _ q6 q12)
                   have q14 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                   have q15 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 10) q14
                   have q16 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) rfl
                   let q17 := Cash.Proof.pre A.a 1 Cash.Proof.eps
                   have q18 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (Cash.Proof.leaf ⟨0, 1, 9⟩ Cash.Proof.eps)
                   have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 A.a) (Cash.Proof.normNeg _ _ _ q15 q16) q18
                   have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 (Shelf.lo s)
                   have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9⟩) (⟨10, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                   have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q17) rfl
                   have q23 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨10, 0, 0⟩ q17)
                   have q24 := Cash.Proof.hmul _ _ _ _ _ q20 (@Cash.Proof.hpos ℝ q5 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q21 q22 q23)
                   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
                   have q26 := Cash.Proof.preL (rexp i) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q17)
                   have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) q26 rfl
                   have q28 := Cash.Proof.mulR _ _ _ _ _ _ q25 q27 (@Cash.Proof.ajs ℝ _ _ _)
                   have q29 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q13 q24 q28
                   have q31 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q8) rfl
                   have q32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 10) (@Cash.Proof.normAtom ℝ q5 (rexp i)) q31
                   have q33 := Cash.Proof.invOther _ _ _ _ q32 q32 (@Cash.Proof.normAtom ℝ q5 q4)
                   have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                   have q35 := Cash.Proof.normSub _ _ _ _ _ q33 q34 (@Cash.Proof.azr ℝ _ _)
                   have q37 := fun (q30 : 0 < q3⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q35 q30
                   have q39 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                   let q40 := Cash.Proof.leaf ⟨0, 10, 0⟩ q8
                   have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (Cash.Proof.normNeg _ _ _ q32 q39) (@Cash.Proof.azl ℝ q5 q40)
                   have q43 := fun (q38 : q3 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q41 q38
                   have q44 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q3))
                   have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
                   have q47 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q13 (@Cash.Proof.hpos ℝ q5 (⟨10, 0, 0⟩) rfl) q46
                   have q48 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                   have q50 := fun (q45 : Cash.Proof.Holds Cash.Proof.Kind.ge q40) => have q49 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q45 q47 q48 :); (Cash.Proof.hfalse q49 :)
                   have q51 := Or.resolve_right (Or.imp q37 q43 (And.left q44)) q50
                   let q52 := Cash.Proof.pre q4 1 Cash.Proof.eps
                   have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q52) (@Eq.refl Bool true)
                   have q54 := Cash.Proof.preL (rexp i) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q52)
                   have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 (@Eq.refl Bool true)
                   let q56 := Cash.Proof.pre (rexp i) 1 q52
                   have q57 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q52) (Cash.Proof.leaf ⟨1, 0, 0⟩ q56)
                   have q58 := Cash.Proof.hmul _ _ _ _ _ q11 q51 (Cash.Proof.mulL _ _ _ _ _ _ q53 q55 q57)
                   have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q5 q52) (@Eq.refl Bool true)
                   have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q56) (@Eq.refl Bool true)
                   have q61 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 10, 0⟩ q52) (Cash.Proof.leaf ⟨10, 0, 0⟩ q56)
                   have q62 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q58 (@Cash.Proof.hpos ℝ q5 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q59 q60 q61)
                   let q63 := Cash.Proof.pre (rexp i) 1 q17
                   have q64 := @Cash.Proof.cLeaf ℝ q5 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
                   have q66 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp i)) (@Cash.Proof.normAtom ℝ q5 A.a) q65
                   have q67 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q52) (Cash.Proof.leaf ⟨0, 1, 0⟩ q63)
                   have q68 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (Cash.Proof.normNeg _ _ _ q66 q64) q67
                   have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q52) rfl
                   have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q5 q63) rfl
                   have q72 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨10, 0, 0⟩ q52) (Cash.Proof.leaf ⟨0, 10, 0⟩ q63)
                   have q76 := fun (q74 : q3 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q41 q74
                   have q78 := @Cash.Proof.cLeaf ℝ q5 q56 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                   have q79 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q54 rfl
                   have q80 := @Cash.Proof.normMul ℝ _ q3 (q3⁻¹) (Cash.Proof.leaf ⟨10, 0, 0⟩ q8) (Cash.Proof.leaf ⟨1, 0, 0⟩ q52) (Cash.Proof.leaf ⟨10, 0, 0⟩ q56) q32 q33 q79
                   have q81 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 10, 0⟩ q56)
                   have q82 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q80 q78) q81
                   have q84 := fun (q77 : q3 * q3⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q82 q77
                   have q87 := fun (q85 : Cash.Proof.Holds Cash.Proof.Kind.eq q40) => have q86 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q85 q47 q48 :); (Cash.Proof.hfalse q86 :)
                   have q88 := Or.resolve_left (Or.imp q76 q84 (And.right (And.right q44))) q87
                   have q89 := Cash.Proof.hadd _ _ _ _ _ q88 q11 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q6 (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _))
                   have q93 := fun (q1 : ¬q4 ≤ rexp i * A.a) => have q69 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q68 (Cash.Proof.negLE _ _ _ q1) :); have q73 := (Cash.Proof.hmul _ _ _ _ _ q69 (@Cash.Proof.hpos ℝ q5 (⟨10, 0, 0⟩) rfl)
                     (Cash.Proof.mulL _ _ _ _ _ _ q70 q71 q72) :); have q90 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q73 q89 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :);
                     have q91 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q62 q90 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q52 _ _ (@Eq.refl Bool true)) (@Cash.Proof.right1 ℝ _ _ _ _ _ _
                     (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q78 q12) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.azl ℝ _ _)) :); have q92 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q29 q91 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                     (@Cash.Proof.cLeaf ℝ _ q63 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q8 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q92 :)
                   exact Classical.byContradiction q93)
  · rw [shift_b]; (set_option backward.isDefEq.respectTransparency false in
                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                   have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q4
                   let q6 := Cash.Proof.pre (rexp i) 1 Cash.Proof.eps
                   have q7 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                   have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp i)) q5 q7
                   have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 ep
                   have q10 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                   have q11 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q9 (Cash.Proof.right0 _ _ _ _ _ q4 q10)
                   let q12 := Cash.Proof.pre A.b 1 Cash.Proof.eps
                   have q13 := @Cash.Proof.cLeaf ℝ q3 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 A.b) q13
                   have q15 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
                   have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 10) q14 q15
                   have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 (Shelf.hi s)
                   have q18 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                   have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q3 q12) rfl
                   have q20 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 9⟩ q12)
                   have q21 := Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 9⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q18 q19 q20)
                   have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                   have q23 := Cash.Proof.preL (rexp i) _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q12)
                   have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 9⟩) (⟨0, 1, 9⟩) q23 rfl
                   have q25 := Cash.Proof.mulR _ _ _ _ _ _ q22 q24 (@Cash.Proof.ajs ℝ _ _ _)
                   have q26 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q11 q21 q25
                   have q27 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q6) rfl
                   have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 10) (@Cash.Proof.normAtom ℝ q3 (rexp i)) q27
                   have q29 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                   have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp i)) (@Cash.Proof.normAtom ℝ q3 A.b) q30
                   have q32 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp i) 1 q12)) (Cash.Proof.leaf ⟨0, 10, 0⟩ q6)
                   have q33 := Cash.Proof.normSub _ _ _ _ _ q31 (Cash.Proof.normNeg _ _ _ q28 q29) q32
                   have q35 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (rexp i) 1 q12)
                   have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) q35 rfl
                   have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                   have q38 := Cash.Proof.mulL _ _ _ _ _ _ q36 q37 (@Cash.Proof.aj ℝ _ _ _)
                   have q41 := fun (q1 : ¬rexp i * A.b ≤ 10 * rexp i) => have q34 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q33 (Cash.Proof.negLE _ _ _ q1) :); have q39 := (Cash.Proof.hmul _ _ _ _ _ q34 (@Cash.Proof.hpos ℝ q3
                     (⟨1, 0, 9⟩) rfl) q38 :); have q40 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q26 q39 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q6 _ _ rfl)
                     (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q40 :)
                   exact Classical.byContradiction q41)
  · rw [shift_a,shift_b]; (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                           let q3 := 10 * rexp i
                           let q4 := q3⁻¹
                           let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                           have q6 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q6
                           let q8 := Cash.Proof.pre (rexp i) 1 Cash.Proof.eps
                           let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                           have q10 := @Cash.Proof.ajs ℝ q5 q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                           have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp i)) q7 q10
                           have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 ep
                           have q13 := Cash.Proof.right0 _ _ _ _ _ q6 (@Cash.Proof.azl ℝ q5 q9)
                           have q14 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) q12 q13
                           have q15 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                           have q16 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 10) q15
                           have q17 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) rfl
                           let q18 := Cash.Proof.pre A.a 1 Cash.Proof.eps
                           have q19 := @Cash.Proof.cLeaf ℝ q5 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 A.a) q19
                           let q21 := Cash.Proof.pre A.b 1 Cash.Proof.eps
                           let q22 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
                           have q23 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q21) q22
                           have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 A.b) q20 q23
                           have q25 := @Cash.Proof.ajs ℝ q5 q22 (Cash.Proof.leaf ⟨0, 1, 9⟩ Cash.Proof.eps)
                           have q26 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 9⟩ Cash.Proof.eps) q22) (Cash.Proof.leaf ⟨1, 0, 0⟩ q21)
                           have q27 := Cash.Proof.normSub _ _ _ _ _ q24 (Cash.Proof.normNeg _ _ _ q16 q17) (Cash.Proof.left0 _ _ _ _ _ q25 q26)
                           have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 (Shelf.gap s)
                           have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q21) rfl
                           have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9⟩) (⟨10, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                           have q31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q5 q18) rfl
                           have q32 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 10, 0⟩ q18)
                           have q33 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 10, 0⟩ q18)) (Cash.Proof.leaf ⟨10, 0, 0⟩ q21)
                           have q34 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q30 q31 q32) q29 q33
                           have q35 := Cash.Proof.hmul _ _ _ _ _ q28 (@Cash.Proof.hpos ℝ q5 (⟨10, 0, 0⟩) rfl) q34
                           have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
                           have q37 := Cash.Proof.preL (rexp i) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q18)
                           have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) q37 rfl
                           have q39 := Cash.Proof.mulR _ _ _ _ _ _ q36 q38 (@Cash.Proof.ajs ℝ _ _ _)
                           have q40 := Cash.Proof.preL (rexp i) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q21)
                           have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) q40 rfl
                           have q42 := Cash.Proof.mulR _ _ _ _ _ _ q39 q41 (@Cash.Proof.ajs ℝ _ _ _)
                           have q43 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q14 q35 q42
                           have q45 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q8) rfl
                           have q46 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 10) (@Cash.Proof.normAtom ℝ q5 (rexp i)) q45
                           have q47 := Cash.Proof.invOther _ _ _ _ q46 q46 (@Cash.Proof.normAtom ℝ q5 q4)
                           have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                           have q49 := Cash.Proof.normSub _ _ _ _ _ q47 q48 (@Cash.Proof.azr ℝ _ _)
                           have q51 := fun (q44 : 0 < q3⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q49 q44
                           have q53 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                           let q54 := Cash.Proof.leaf ⟨0, 10, 0⟩ q8
                           have q55 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (Cash.Proof.normNeg _ _ _ q46 q53) (@Cash.Proof.azl ℝ q5 q54)
                           have q57 := fun (q52 : q3 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q55 q52
                           have q58 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q3))
                           have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
                           have q61 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q14 (@Cash.Proof.hpos ℝ q5 (⟨10, 0, 0⟩) rfl) q60
                           have q62 := @Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                           have q64 := fun (q59 : Cash.Proof.Holds Cash.Proof.Kind.ge q54) => have q63 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q59 q61 q62 :); (Cash.Proof.hfalse q63 :)
                           have q65 := Or.resolve_right (Or.imp q51 q57 (And.left q58)) q64
                           let q66 := Cash.Proof.pre q4 1 Cash.Proof.eps
                           have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q66) (@Eq.refl Bool true)
                           have q68 := Cash.Proof.preL (rexp i) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q66)
                           have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 (@Eq.refl Bool true)
                           let q70 := Cash.Proof.pre (rexp i) 1 q66
                           have q71 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q66) (Cash.Proof.leaf ⟨1, 0, 0⟩ q70)
                           have q72 := Cash.Proof.hmul _ _ _ _ _ q12 q65 (Cash.Proof.mulL _ _ _ _ _ _ q67 q69 q71)
                           have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q70) (@Eq.refl Bool true)
                           have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q5 q66) (@Eq.refl Bool true)
                           have q75 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨10, 0, 0⟩ q70) (Cash.Proof.leaf ⟨0, 10, 0⟩ q66)
                           have q76 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q72 (@Cash.Proof.hpos ℝ q5 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q73 q74 q75)
                           have q79 := fun (q77 : q3 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q55 q77
                           have q81 := @Cash.Proof.cLeaf ℝ q5 q70 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                           have q82 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q68 rfl
                           have q83 := @Cash.Proof.normMul ℝ _ q3 (q3⁻¹) (Cash.Proof.leaf ⟨10, 0, 0⟩ q8) (Cash.Proof.leaf ⟨1, 0, 0⟩ q66) (Cash.Proof.leaf ⟨10, 0, 0⟩ q70) q46 q47 q82
                           have q84 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 10, 0⟩ q70)
                           have q85 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q83 q81) q84
                           have q87 := fun (q80 : q3 * q3⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q85 q80
                           have q90 := fun (q88 : Cash.Proof.Holds Cash.Proof.Kind.eq q54) => have q89 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q88 q61 q62 :); (Cash.Proof.hfalse q89 :)
                           have q91 := Or.resolve_left (Or.imp q79 q87 (And.right (And.right q58))) q90
                           have q92 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q76 q91 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q81 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                           have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                           have q94 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp i)) (@Cash.Proof.normAtom ℝ q5 A.b) q93
                           let q95 := Cash.Proof.pre (rexp i) 1 q18
                           have q96 := @Cash.Proof.cLeaf ℝ q5 q95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
                           have q98 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp i)) (@Cash.Proof.normAtom ℝ q5 A.a) q97
                           let q99 := Cash.Proof.pre (rexp i) 1 q21
                           have q100 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q99) (Cash.Proof.leaf ⟨0, 1, 0⟩ q95)
                           have q101 := Cash.Proof.normSub _ _ _ _ _ q94 (Cash.Proof.normNeg _ _ _ q98 q96) q100
                           have q102 := @Cash.Proof.cLeaf ℝ q5 q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q103 := @Cash.Proof.cLeaf ℝ q5 q95 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q104 := Cash.Proof.both _ _ _ _ _ _ _ q102 q103 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                           have q105 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) (Cash.Proof.normNeg _ _ _ q101 q104) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                           have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q5 q99) rfl
                           have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q95) rfl
                           have q109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q66) rfl
                           let q110 := Cash.Proof.leaf ⟨10, 0, 0⟩ q95
                           let q111 := Cash.Proof.leaf ⟨10, 0, 0⟩ q66
                           have q112 := Cash.Proof.mulL _ _ _ _ _ _ q108 q109 (@Cash.Proof.aj ℝ q5 q110 q111)
                           let q113 := Cash.Proof.leaf ⟨0, 10, 0⟩ q99
                           have q114 := @Cash.Proof.aj ℝ q5 q113 (Cash.Proof.node q110 q111)
                           let q116 := Cash.Proof.node q9 q111
                           have q117 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q111 q9) (@Cash.Proof.aj ℝ q5 q110 q116)
                           let q118 := Cash.Proof.node q110 q116
                           have q119 := Cash.Proof.left1 _ _ _ _ _ q117 (@Cash.Proof.aj ℝ q5 q113 q118)
                           have q120 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q113 q118)
                           have q122 := @Cash.Proof.cLeaf ℝ q5 q66 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                           have q123 := @Cash.Proof.right1 ℝ _ q9 q111 (Cash.Proof.leaf ⟨0, 10, 0⟩ q66) Cash.Proof.z q9 q122 (@Cash.Proof.azr ℝ q5 q9)
                           have q124 := Cash.Proof.right1 _ _ _ _ _ q123 (@Cash.Proof.aj ℝ q5 q110 q9)
                           have q125 := @Cash.Proof.aj ℝ q5 q113 (Cash.Proof.node q110 q9)
                           have q126 := Cash.Proof.both _ _ _ _ _ _ _ q6 (Cash.Proof.right1 _ _ _ _ _ q124 q125) (@Cash.Proof.azl ℝ _ _)
                           have q129 := fun (q1 : ¬q4 ≤ rexp i * A.b - rexp i * A.a) => have q106 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q105 (@Cash.Proof.negLE ℝ _ q4 _ q1) :); have q115 := (Cash.Proof.hmul _ _ _ _ _ q106
                             (@Cash.Proof.hpos ℝ q5 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q107 q112 q114) :); have q121 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q115 q12 (Cash.Proof.right1 _ _ _ _ _ q119 q120) :);
                             have q127 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q92 q121 q126 :); have q128 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q43 q127
                             (@Cash.Proof.both ℝ _ _ _ q113 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q99 _ _ (@Eq.refl Bool true)) (@Cash.Proof.both ℝ _ _ _ q110 q9 _ _ _ (@Cash.Proof.cLeaf ℝ _ q95 _ _ (@Eq.refl Bool true))
                             (@Cash.Proof.cLeaf ℝ _ q8 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q128 :)
                           exact Classical.byContradiction q129)

omit [IsGalois ℚ K] in
lemma supplied_dev (z : Batch P K) {w T : ℝ} (w0 : 0 ≤ w)
    (r : A.b ≤ 2*A.a) (cube : z.Cube w) (tag : z.Tagged ι A m)
    (lo : baseW K w - m*A.ell - 1 ≤ z.e)
    (ht : 0 ≤ T) (cap : Caps P ι m T) :
    dev w z ≤ 2 + m + d K * (T + |rdLog K|) := by
  have radius := cap.cube z A r tag w cube
  change z.e ≤ d K * _ - _ at radius
  have lg : A.ell ≤ 1 := by
    apply (log_le_sub_one_of_pos (div_pos A.pos' A.pos)).trans
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q3 := Cash.Proof.pre A.a 1 Cash.Proof.eps
     have q4 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q3) rfl
     have q5 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 2) (@Cash.Proof.normAtom ℝ q2 A.a) q4
     let q6 := Cash.Proof.pre A.b 1 Cash.Proof.eps
     have q7 := @Cash.Proof.cLeaf ℝ q2 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 A.b) q7
     have q9 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ q3) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
     have q10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q5 q8 q9) r
     have q11 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q3) rfl
     have q12 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q2 q6) rfl
     have q13 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.leaf ⟨0, 1, 1⟩ q6)
     have q14 := Cash.Proof.hmul _ _ _ _ _ q10 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q11 q12 q13)
     have q17 := fun (q15 : 0 < A.a⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
       (@Cash.Proof.azr ℝ _ _)) q15
     have q19 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 A.a) q19
     let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q3
     have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q20 (@Cash.Proof.azl ℝ q2 q21)
     have q24 := fun (q18 : A.a ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 q18
     have q25 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 A.a))
     have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q28 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
     have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 A.a) q27 q28
     have q30 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 (Band.pos A)
     have q31 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q33 := fun (q26 : Cash.Proof.Holds Cash.Proof.Kind.ge q21) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q26 q30 q31)
     have q34 := Or.resolve_right (Or.imp q17 q24 (And.left q25)) q33
     let q35 := Cash.Proof.pre A.a⁻¹ 1 Cash.Proof.eps
     have q36 := Cash.Proof.preL A.a _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q35)
     have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
     have q38 := Cash.Proof.preL A.b _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q35)
     have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q38 rfl
     let q40 := Cash.Proof.pre A.a 1 q35
     let q41 := Cash.Proof.pre A.b 1 q35
     have q42 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q40) (Cash.Proof.leaf ⟨0, 1, 1⟩ q41)
     have q43 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q14 q34 (Cash.Proof.mulL _ _ _ _ _ _ q37 q39 q42)
     have q46 := fun (q44 : A.a = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q22 q44
     have q48 := @Cash.Proof.cLeaf ℝ q2 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q49 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 A.a) (@Cash.Proof.normAtom ℝ q2 (A.a⁻¹)) q37
     have q50 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
     have q51 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q49 q48) q50
     have q53 := fun (q47 : A.a * A.a⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q51 q47
     have q56 := fun (q54 : Cash.Proof.Holds Cash.Proof.Kind.eq q21) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q54 q30 q31)
     have q57 := Or.resolve_left (Or.imp q46 q53 (And.right (And.right q25))) q56
     have q58 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q59 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q58
     have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
     let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
     have q62 := @Cash.Proof.normMul ℝ _ A.b (A.a⁻¹) (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) q61 (@Cash.Proof.normAtom ℝ q2 A.b) (@Cash.Proof.normAtom ℝ q2 (A.a⁻¹)) q60
     have q63 := @Cash.Proof.ajs ℝ q2 q61 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q64 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 A.b A.a) q62) q59 q63
     have q65 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     have q66 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q61
     have q67 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q61 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
       ⟨0, 2, 0⟩ Cash.Proof.eps) q61) q65 q66
     have q69 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
     have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q2 q41) (@Eq.refl Bool true)
     have q71 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q41)
     have q75 := fun (q1 : ¬A.b / A.a - 1 ≤ 1) => have q68 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q64 q59 q67) (Cash.Proof.negLE _ _ _ q1) :); have q72 := (Cash.Proof.hmul _ _ _ _ _ q68
       (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q69 q70 q71) :); have q73 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q57 q72 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q58
       (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q74 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q43 q73 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q48 (@Cash.Proof.cLeaf ℝ _ q41 _ _ (@Eq.refl Bool true))
       (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q74 :)
     exact Classical.byContradiction q75)
  have e : exp (-w) ≤ 1 := exp_le_one_iff.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                   have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                   have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))
                                                   have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 w) q3 q4
                                                   have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 w0
                                                   have q7 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre w 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 w) q7
                                                   have q9 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))
                                                   have q12 := fun (q1 : ¬-w ≤ 0) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q8 q3 q9) (Cash.Proof.negLE _ _ _ q1) :);
                                                     (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q6 q10 q7) :)
                                                   exact Classical.byContradiction q12))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := rdLog K
   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q6 : ℝ := Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps
   let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
   have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast m)) q5 (@Cash.Proof.azr ℝ q4 q7)
   have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (@Cash.Rules.natNonneg ℝ q4 m)
   let q10 := Cash.Proof.pre (Band.ell A) 1 Cash.Proof.eps
   have q11 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Band.ell A)) q11
   have q13 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
   have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q12 q13
   have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 lg
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
   have q17 := Cash.Proof.preL (Nat.cast m) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q10)
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q17 rfl
   have q19 := Cash.Proof.mulR _ _ _ _ _ _ q16 q18 (@Cash.Proof.ajs ℝ _ q7 _)
   have q20 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre T 1 Cash.Proof.eps)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 q20) rfl
   let q22 := Cash.Proof.pre |q3| 1 Cash.Proof.eps
   have q23 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q22)
   have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
   let q25 := Cash.Proof.pre (d K) 1 (Cash.Proof.pre T 1 Cash.Proof.eps)
   let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
   let q27 := Cash.Proof.pre (d K) 1 q22
   let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
   have q29 := Cash.Proof.mulR _ _ _ _ _ _ q21 q24 (@Cash.Proof.aj ℝ q4 q26 q28)
   have q30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (d K)) (@Cash.Proof.normAdd ℝ _ T _ _ _ _ (@Cash.Proof.normAtom ℝ _ T) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.aj ℝ _ _ _)) q29
   have q31 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ q7 _ (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.normAtom ℝ q4 (Nat.cast m)) (@Cash.Proof.aj ℝ _ _ q7)) q30 (@Cash.Proof.both ℝ _ _ q7 q26 q28 _ _ _
     (@Cash.Proof.aj ℝ _ _ q26) (@Cash.Proof.ajs ℝ _ q7 q28) (@Cash.Proof.aj ℝ _ _ _))
   have q32 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q33 := @Cash.Proof.cLeaf ℝ q4 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q34 := Cash.Proof.both _ _ _ _ _ _ _ q32 q33 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q35 := @Cash.Proof.cLeaf ℝ q4 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q36 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q37 := Cash.Proof.leaf ⟨0, 1, 0⟩ q27
   let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
   have q39 := @Cash.Proof.both ℝ _ q28 q7 q37 q38 Cash.Proof.z Cash.Proof.z Cash.Proof.z q35 q36 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q40 := Cash.Proof.both _ _ _ _ _ _ _ q34 q39 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q41 := Batch.e z - d K * w
   let q42 := |q41|
   have q43 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (@Cash.Proof.normAtom ℝ q4 q42) (@Cash.Proof.aj ℝ _ _ _)
   have q44 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   let q45 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
   have q46 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q45
   let q47 := Cash.Proof.pre q42 1 Cash.Proof.eps
   let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ q47
   let q49 := Cash.Proof.node q38 q48
   have q50 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q48 q38) (@Cash.Proof.aj ℝ q4 q37 q49)
   have q51 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q45) (Cash.Proof.node q37 q49)
   have q52 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q44 q46) q50 q51
   have q53 := Cash.Proof.normSub _ _ _ _ _ q43 (Cash.Proof.normNeg _ _ _ q31 q40) q52
   have q56 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre w 1 Cash.Proof.eps)
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 q56) rfl
   have q58 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (d K)) (@Cash.Proof.normAtom ℝ q4 w) q57
   let q59 := Cash.Proof.pre (d K) 1 (Cash.Proof.pre w 1 Cash.Proof.eps)
   have q60 := @Cash.Proof.cLeaf ℝ q4 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Batch.e z)) (Cash.Proof.normNeg _ _ _ q58 q60) (@Cash.Proof.aj ℝ _ _ _)
   have q62 := @Cash.Proof.cLeaf ℝ q4 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q63 := Cash.Proof.leaf ⟨0, 1, 0⟩ q47
   have q64 := @Cash.Proof.normNeg ℝ _ q42 q48 q63 (@Cash.Proof.normAtom ℝ q4 q42) q62
   let q65 := Cash.Proof.leaf ⟨0, 1, 0⟩ q59
   let q66 := Cash.Proof.pre (Batch.e z) 1 Cash.Proof.eps
   let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
   let q68 := Cash.Proof.node q65 q63
   have q69 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q65 q63) (@Cash.Proof.aj ℝ q4 q67 q68)
   have q71 := fun (q55 : |q41| = q41) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q61 q64 q69) q55
   have q73 := @Cash.Proof.cLeaf ℝ q4 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q74 := @Cash.Proof.cLeaf ℝ q4 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q75 := Cash.Proof.both _ _ _ _ _ _ _ q73 q74 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q76 := Cash.Proof.leaf ⟨1, 0, 0⟩ q59
   let q77 := Cash.Proof.leaf ⟨0, 1, 0⟩ q66
   let q78 := Cash.Proof.node q76 q63
   have q79 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q76 q63) (@Cash.Proof.aj ℝ q4 q77 q78)
   have q80 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q61 q75) q64 q79
   have q82 := fun (q72 : |q41| = -q41) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q80 q72
   have q83 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 q41))
   let q85 := Cash.Proof.pre (rexp (-w)) 1 Cash.Proof.eps
   have q86 := Cash.Proof.preL T _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q85)
   have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 rfl
   have q88 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 T) (@Cash.Proof.normAtom ℝ q4 (rexp (-w))) q87
   have q89 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 w) q88 (@Cash.Proof.aj ℝ _ _ _)
   have q90 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q91 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q90
   let q92 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q92) rfl
   have q94 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q91 q93
   have q95 := @Cash.Proof.cLeaf ℝ q4 q92 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q96 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 q3 2) q94) q95
   have q97 := Cash.Proof.normSub _ _ _ _ _ q89 q96 (@Cash.Proof.ajs ℝ _ _ _)
   have q98 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 (Cash.Proof.pre T 1 q85))
   have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 rfl
   let q100 := Cash.Proof.pre (d K) 1 (Cash.Proof.pre T 1 q85)
   let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ q100
   have q102 := Cash.Proof.mulR _ _ _ _ _ _ q57 q99 (@Cash.Proof.ajs ℝ q4 q76 q101)
   have q103 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q92)
   have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q103 rfl
   let q105 := Cash.Proof.pre (d K) 1 q92
   let q106 := Cash.Proof.leaf ⟨0, 1, 1⟩ q105
   have q107 := @Cash.Proof.aj ℝ q4 q106 (Cash.Proof.node q101 q76)
   have q108 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (d K)) q97 (Cash.Proof.mulR _ _ _ _ _ _ q104 q102 q107)
   let q109 := Cash.Proof.pre (Nat.cast m) 1 q10
   have q110 := @Cash.Proof.cLeaf ℝ q4 q109 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q111 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ q7 _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast m)) (@Cash.Proof.normAtom ℝ q4 (Band.ell A)) (@Cash.Proof.mLeaf ℝ _ q6 q10 _ _ _ _ q17 rfl)) q110
   let q112 := Cash.Proof.leaf ⟨0, 1, 0⟩ q109
   let q113 := Cash.Proof.node q112 q101
   have q114 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q101 q112) (@Cash.Proof.aj ℝ q4 q113 q76)
   have q115 := @Cash.Proof.aj ℝ q4 q106 (Cash.Proof.node q113 q76)
   have q116 := Cash.Proof.normSub _ _ _ _ _ q108 q111 (Cash.Proof.left1 _ _ _ _ _ q114 q115)
   have q117 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Batch.e z)) q73
   let q118 := Cash.Proof.node q101 q77
   have q119 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q101 q77) (@Cash.Proof.aj ℝ q4 q112 q118)
   let q120 := Cash.Proof.node q112 q118
   have q121 := Cash.Proof.left0 _ _ _ _ _ q119 (@Cash.Proof.aj ℝ q4 q120 q76)
   have q122 := @Cash.Proof.aj ℝ q4 q106 (Cash.Proof.node q120 q76)
   have q123 := Cash.Proof.normSub _ _ _ _ _ q116 q117 (Cash.Proof.left1 _ _ _ _ _ q121 q122)
   have q124 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q123 radius
   have q125 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) q124 (@Cash.Proof.right0 ℝ _ q106 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q106) (@Cash.Proof.aj ℝ _ _ _))
   have q126 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q127 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q106 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) Cash.Proof.z q106 q126 (@Cash.Proof.azl ℝ q4 q106)
   let q128 := Cash.Proof.node q106 q45
   have q129 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q45 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q106) q106 q128 q127 (@Cash.Proof.aj ℝ q4 q106 q45)
   let q130 := Cash.Proof.node q118 q37
   have q131 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q118 q37) (@Cash.Proof.aj ℝ q4 q112 q130)
   let q132 := Cash.Proof.node q112 q130
   let q133 := Cash.Proof.node q76 q49
   have q134 := Cash.Proof.both _ _ _ _ _ _ _ q131 (@Cash.Proof.aj ℝ q4 q76 q49) (@Cash.Proof.aj ℝ q4 q132 q133)
   have q135 := @Cash.Proof.aj ℝ q4 q128 (Cash.Proof.node q132 q133)
   have q137 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q138 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
   have q139 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Band.ell A)) q137 q138
   have q140 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q139 (Band.ell_pos A)
   have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
   have q142 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 Cash.Proof.eps))
   have q143 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (d K)) q137 q142
   have q144 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q143 (@d_pos _ _ qi2)
   have q145 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre T 1 Cash.Proof.eps))
   have q146 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 T) q137 q145
   have q147 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q146 ht
   have q148 := @Cash.Proof.cLeaf ℝ q4 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q149 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp (-w))) q148
   have q150 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q85)
   have q151 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q149 q150
   have q152 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q151 e
   have q153 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q25) rfl
   have q154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 q86) rfl
   let q155 := Cash.Proof.leaf ⟨0, 1, 0⟩ q100
   have q156 := Cash.Proof.mulR _ _ _ _ _ _ q153 q154 (@Cash.Proof.aj ℝ q4 q26 q155)
   have q157 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q144 q147 q21) q152 q156
   have q158 := @Cash.Proof.cLeaf ℝ q4 q92 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q159 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNeg ℝ _ q3 _ _ (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.cLeaf ℝ _ q92 _ _ rfl)) q158
   let q160 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
   have q161 := @Cash.Proof.ajs ℝ q4 q160 (Cash.Proof.leaf ⟨1, 0, 0⟩ q92)
   have q162 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q3|)) q159 q161
   have q163 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 q3))
   have q164 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q162 (And.left q163)
   have q165 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q103 rfl
   have q166 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q105) q28
   have q167 := Cash.Proof.hmul _ _ _ _ _ q144 q164 (Cash.Proof.mulR _ _ _ _ _ _ q165 q24 q166)
   have q168 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q105) (@Eq.refl Bool true)
   have q169 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q27) (@Eq.refl Bool true)
   let q170 := Cash.Proof.leaf ⟨1, 0, 1⟩ q105
   let q171 := Cash.Proof.leaf ⟨1, 0, 1⟩ q27
   have q172 := Cash.Proof.mulL _ _ _ _ _ _ q168 q169 (@Cash.Proof.aj ℝ q4 q170 q171)
   have q173 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q167 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q172
   have q174 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q157 q173 (@Cash.Proof.both ℝ _ q26 q155 q170 q171 _ _ _ (@Cash.Proof.ajs ℝ _ q26 q170) (@Cash.Proof.aj ℝ _ q155 q171) (@Cash.Proof.aj ℝ _ _ _))
   have q175 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q174 q9 (@Cash.Proof.left1 ℝ _ _ _ q7 _ _ (@Cash.Proof.aj ℝ _ _ q7) (@Cash.Proof.aj ℝ _ _ _))
   have q176 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q9 q140 q141) q175 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ q7 _ _ _ (@Cash.Proof.aj ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ q7)) (@Cash.Proof.aj ℝ _ _ _))
   have q177 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q3|)) q5 (@Cash.Proof.azr ℝ q4 q160)
   have q178 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q177 (And.left (@Cash.Rules.abs_rule ℝ q4 q3))
   have q179 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q144 q178 q24) (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q169
   have q180 := @Cash.Proof.aLeaf ℝ q4 q27 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
   let q181 := Cash.Proof.node q155 q28
   have q182 := @Cash.Proof.left1 ℝ _ q155 q171 q171 q28 q181 q180 (@Cash.Proof.aj ℝ q4 q155 q28)
   let q183 := Cash.Proof.leaf ⟨1, 0, 0⟩ q109
   have q184 := Cash.Proof.left1 _ _ _ _ _ q182 (@Cash.Proof.aj ℝ q4 q183 q181)
   let q185 := Cash.Proof.node q183 q181
   have q186 := Cash.Proof.left0 _ _ _ _ _ q184 (@Cash.Proof.aj ℝ q4 q185 q7)
   have q187 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q170 q26) (Cash.Proof.node q185 q7)
   have q188 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q176 q179 (Cash.Proof.left1 _ _ _ _ _ q186 q187)
   have q189 := @Cash.Proof.cLeaf ℝ q4 q105 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q190 := @Cash.Proof.cLeaf ℝ q4 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q191 := @Cash.Proof.both ℝ _ q106 q45 q170 q26 Cash.Proof.z Cash.Proof.z Cash.Proof.z q189 q190 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q192 := @Cash.Proof.cLeaf ℝ q4 q109 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q193 := @Cash.Proof.cLeaf ℝ q4 q100 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q194 := @Cash.Proof.left0 ℝ _ q101 q77 q155 Cash.Proof.z q77 q193 (@Cash.Proof.azl ℝ q4 q77)
   have q195 := @Cash.Proof.cLeaf ℝ q4 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q196 := @Cash.Proof.both ℝ _ q118 q37 q155 q28 q77 Cash.Proof.z q77 q194 q195 (@Cash.Proof.azr ℝ q4 q77)
   have q197 := @Cash.Proof.both ℝ _ q112 q130 q183 q181 Cash.Proof.z q77 q77 q192 q196 (@Cash.Proof.azl ℝ q4 q77)
   have q198 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q199 := @Cash.Proof.left0 ℝ _ q38 q48 q7 Cash.Proof.z q48 q198 (@Cash.Proof.azl ℝ q4 q48)
   let q200 := Cash.Proof.node q76 q48
   have q201 := @Cash.Proof.left1 ℝ _ q76 q49 q7 q48 q200 q199 (@Cash.Proof.aj ℝ q4 q76 q48)
   have q202 := Cash.Proof.both _ _ _ _ _ _ _ q197 q201 (@Cash.Proof.aj ℝ q4 q77 q200)
   have q203 := Cash.Proof.both _ _ _ _ _ _ _ q191 q202 (@Cash.Proof.azl ℝ q4 (Cash.Proof.node q77 q200))
   have q205 := @Cash.Proof.cLeaf ℝ q4 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q206 := Cash.Proof.both _ _ _ _ _ _ _ q74 q205 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q207 := Cash.Proof.both _ _ _ _ _ _ _ q73 q206 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q211 := Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ q3 _) (@Cash.Proof.normMul ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.invConst ℝ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) q90) q93)) q95
   have q212 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 w) q211 (@Cash.Proof.ajs ℝ _ _ _)
   have q213 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (d K)) q212 (@Cash.Proof.mulR ℝ _ _ _ _ q106 q76 _ q104 q57 (@Cash.Proof.aj ℝ _ q106 q76))
   have q214 := Cash.Proof.normSub _ _ _ _ _ q213 q111 (@Cash.Proof.left1 ℝ _ q106 q76 q112 _ _ (@Cash.Proof.ajs ℝ _ q76 q112) (@Cash.Proof.aj ℝ _ q106 _))
   have q215 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q4) q126
   have q216 := Cash.Proof.normSub (baseW K w - Nat.cast m * Band.ell A) _ _ _ _ q214 q215 (@Cash.Proof.left0 ℝ _ q106 _ _ _ _ (@Cash.Proof.ajs ℝ _ q106 _) (@Cash.Proof.aj ℝ _ _ _))
   have q217 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q218 := Cash.Proof.both _ _ _ _ _ _ _ q217 q189 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q219 := Cash.Proof.both _ _ _ _ _ _ _ q192 q60 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q220 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q170
   have q221 := @Cash.Proof.both ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q106) (Cash.Proof.node q112 q76) q220 (Cash.Proof.node q183 q65) Cash.Proof.z Cash.Proof.z Cash.Proof.z q218 q219
     (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q222 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Batch.e z)) (Cash.Proof.normNeg _ _ _ q216 q221) (@Cash.Proof.right1 ℝ _ q220 _ q67 _ _ (@Cash.Proof.right0 ℝ _ q183 q65 q67 _ _ (@Cash.Proof.ajs ℝ _ q67 q183)
     (@Cash.Proof.aj ℝ _ _ q65)) (@Cash.Proof.aj ℝ _ q220 _))
   have q223 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q222 lo
   have q224 := @Cash.Proof.cLeaf ℝ q4 q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q225 := @Cash.Proof.right1 ℝ _ q183 q67 q77 Cash.Proof.z q183 q224 (@Cash.Proof.azr ℝ q4 q183)
   have q226 := @Cash.Proof.left0 ℝ _ q76 q63 q65 Cash.Proof.z q63 q60 (@Cash.Proof.azl ℝ q4 q63)
   let q227 := Cash.Proof.node q183 q63
   have q228 := @Cash.Proof.both ℝ _ q77 q78 (Cash.Proof.node q183 q67) q65 q183 q63 q227 q225 q226 (@Cash.Proof.aj ℝ q4 q183 q63)
   have q229 := Cash.Proof.right1 _ _ _ _ _ q228 (@Cash.Proof.aj ℝ q4 q220 q227)
   have q230 := And.left (And.right (@Cash.Rules.abs_rule ℝ q4 q3))
   have q231 := @Cash.Proof.cLeaf ℝ q4 q92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q232 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q231
   have q233 := @Cash.Proof.ajs ℝ q4 q160 (Cash.Proof.leaf ⟨0, 1, 0⟩ q92)
   have q234 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q3|)) q232 q233
   have q235 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q234 q230
   have q236 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q103 rfl
   let q237 := Cash.Proof.leaf ⟨0, 1, 0⟩ q105
   have q238 := Cash.Proof.mulR _ _ _ _ _ _ q236 q24 (@Cash.Proof.aj ℝ q4 q237 q28)
   have q239 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q105) rfl
   have q240 := @Cash.Proof.mulL ℝ _ q237 q28 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q106 q171 (Cash.Proof.node q106 q171) q239 q169 (@Cash.Proof.aj ℝ q4 q106 q171)
   have q241 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q144 q235 q238) (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q240
   have q242 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hadd ℝ _ _ _ q26 q171 _ (Cash.Proof.hmul _ _ _ _ _ q144 q147 q21) q179 (@Cash.Proof.aj ℝ _ q26 q171)) q241
     (@Cash.Proof.both ℝ _ q26 q171 q106 q171 _ q28 _ (@Cash.Proof.ajs ℝ _ q26 q106) q180 (@Cash.Proof.aj ℝ _ _ q28))
   have q243 := @Cash.Proof.cLeaf ℝ q4 q105 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q244 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q245 := @Cash.Proof.left1 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q170 q106 Cash.Proof.z (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q243 q244
   have q246 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q26
   let q247 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q26
   have q248 := @Cash.Proof.right0 ℝ _ q106 q26 q220 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q247 q245 q246
   let q249 := Cash.Proof.node q183 q28
   have q250 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q183 q28) (@Cash.Proof.aj ℝ q4 q249 q63)
   have q251 := @Cash.Proof.aj ℝ q4 q247 (Cash.Proof.node q249 q63)
   have q253 := Cash.Proof.both _ _ _ _ _ _ _ q217 q190 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q254 := Cash.Proof.right1 _ _ _ _ _ q195 (@Cash.Proof.azr ℝ q4 q183)
   have q255 := Cash.Proof.left1 _ _ _ _ _ q62 (@Cash.Proof.azr ℝ q4 q38)
   let q256 := Cash.Proof.node q183 q38
   have q257 := @Cash.Proof.both ℝ _ q37 q49 q249 q63 q183 q38 q256 q254 q255 (@Cash.Proof.aj ℝ q4 q183 q38)
   have q258 := Cash.Proof.both _ _ _ _ _ _ _ q253 q257 (@Cash.Proof.azl ℝ q4 q256)
   have q260 := Cash.Proof.both _ _ _ _ _ _ _ q192 q36 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q262 := fun (q1 : ¬dev w z ≤ 2 + Nat.cast m + d K * (T + |q3|)) => have q54 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q53 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q136 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q125 q54
     (Cash.Proof.both _ _ _ _ _ _ _ q129 q134 q135) :); have q204 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q136 q188 q203 :); have q209 := (fun (q84 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q67 q68)) =>
     have q208 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q84 q204 q207 :); (Cash.Proof.hfalse q208 :) :); have q210 := (Or.resolve_left (Or.imp q71 q82 (And.right q83)) q209 :);
     have q252 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hadd _ _ _ _ _ q210 q223 q229) q242 (Cash.Proof.both _ _ _ _ _ _ _ q248 q250 q251) :);
     have q259 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q54 q252 q258 :); have q261 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q9 q15 q19) q259 q260 :); (Cash.Proof.hfalse q261 :)
   exact Classical.byContradiction q262)

lemma high_amt {i : ℝ} (hi : 10 ≤ i) : 2*exp (-i/10) ≤ 1 := by
  rw [neg_div,exp_neg]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   let q4 := rexp (i / 10)
   let q5 := q4⁻¹
   let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q8 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q7
   have q9 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 10) q9
   have q11 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
   have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 i) q10 q11
   have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 hi
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q15 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre i 1 Cash.Proof.eps)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) q15 rfl
   let q17 := Cash.Proof.leaf ⟨1, 0, 9⟩ (Cash.Proof.pre i 1 Cash.Proof.eps)
   have q18 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q17
   have q19 := Cash.Proof.hmul _ _ _ _ _ q13 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 9⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q14 q16 q18)
   have q20 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q21 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q17
   have q22 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q8 q19 (Cash.Proof.right0 _ _ _ _ _ q20 q21)
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q24 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 10) q23
   have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 i) q24 q16
   have q26 := @Cash.Proof.ajs ℝ q6 q17 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q27 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 i 10) q25) (@Cash.Proof.normOne ℝ q6) q26
   have q28 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q29 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre i 1 Cash.Proof.eps) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) rfl
   have q30 := Cash.Proof.both _ _ _ _ _ _ _ q28 q29 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (Cash.Proof.normNeg _ _ _ q27 q30) (@Cash.Proof.ajs ℝ _ _ _)
   have q32 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q31 (add_one_le_exp (i / 10))
   have q33 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q22 q32 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q30 (@Cash.Proof.azl ℝ _ _))
   have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q6) q28
   let q35 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q35) (@Eq.refl Bool true)
   have q37 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.normAtom ℝ q6 q5) q36
   have q38 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ q35) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   let q40 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q40) rfl
   have q42 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q35)
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q42 rfl
   let q44 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
   let q45 := Cash.Proof.pre q4 1 q35
   have q46 := @Cash.Proof.ajs ℝ q6 q44 (Cash.Proof.leaf ⟨2, 0, 0⟩ q45)
   have q49 := @Cash.Proof.cLeaf ℝ q6 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q49
   have q51 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q50 (@Cash.Proof.azl ℝ q6 q44)
   have q53 := fun (q48 : q4 = 0) => @Cash.Proof.certify ℝ _ Cash.Proof.Kind.eq q4 0 q44 q51 q48
   have q55 := @Cash.Proof.cLeaf ℝ q6 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
   have q57 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ q6 q5)
   have q58 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q57 q56
   have q59 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q45)
   have q60 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (Cash.Proof.normNeg _ _ _ q58 q55) q59
   have q62 := fun (q54 : q4 * q4⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q60 q54
   have q63 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q4))
   have q66 := fun (q64 : Cash.Proof.Holds Cash.Proof.Kind.eq q44) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q44 _ _ q64 q33 (@Cash.Proof.cLeaf ℝ _ q40 _ _ (@Eq.refl Bool true)))
   have q67 := Or.resolve_left (Or.imp q53 q62 (And.right (And.right q63))) q66
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q45) (@Eq.refl Bool true)
   have q69 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q45)
   have q70 := Cash.Proof.heqMul _ _ _ q67 (Cash.Proof.mulL _ _ _ _ _ _ q7 q68 q69)
   have q71 := Cash.Proof.hadd _ _ _ _ _ q70 q32 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q20 (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q72 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q19 q71 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q17 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q29
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ _))
   have q74 := fun (q1 : ¬2 * q5 ≤ 1) => have q39 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q37 q34 q38) (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q47 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q33 q39
     (Cash.Proof.mulR _ _ _ _ _ _ q41 q43 q46) :); have q73 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q47 q72 (@Cash.Proof.both ℝ _ _ q44 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q45 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.cLeaf ℝ _ q40 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q73 :)
   exact Classical.byContradiction q74)

theorem Fade.shadow [Laws P] [Rebates P] (h : Fade P ι) (coarse : Coarse P ι) :
    ∃ D A m H, Shadow K D A m H := by
  obtain ⟨C,L,_,l,item⟩ := items coarse
  let i := max 10 L
  have hi : L ≤ i := le_max_right ..
  obtain ⟨n,_,good,_⟩ := interpolate_one (by (set_option backward.isDefEq.respectTransparency false in
                                              let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                              have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                              have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (max 10 L) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (max 10 L)) q4
                                              have q6 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max 10 L) 1 Cash.Proof.eps))
                                              have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q5 q6
                                              have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                              have q10 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q9
                                              have q11 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                              have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 2) q11
                                              have q13 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre L 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                              have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 L) q12 q13
                                              have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 l
                                              have q16 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre L 1 Cash.Proof.eps))
                                              have q17 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q10 q15 (Cash.Proof.right0 _ _ _ _ _ q11 q16)
                                              have q18 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre L 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 L) q18
                                              have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (max 10 L)) q19 (@Cash.Proof.ajs ℝ _ _ _)
                                              have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 hi
                                              have q22 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q17 q21 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q18 (@Cash.Proof.azl ℝ _ _))
                                              have q23 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (max 10 L) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q25 := fun (q1 : ¬0 < i) => have q8 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :);
                                                have q24 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q22 q23 :); (Cash.Proof.hfalse q24 :)
                                              exact Classical.byContradiction q25) : 0 < i) ⟨high_amt (le_max_left ..),le_rfl⟩
  let m := n false
  have dy : Dyad i m := good false
  let D := 10 * exp i
  let H := d K * (C * m^2 * exp (-i) * i) + (m:ℝ)^2 * envelope K D / 2
  obtain ⟨T,ht,cap⟩ := caps P ι m
  let V := 2 + m + d K * (T + |rdLog K|)
  suffices sh : ∃ A, Shadow K D A m H from ⟨D, sh.imp (fun _ k => ⟨m,H,k⟩)⟩
  apply h.project dy.pos (V := V)
  have width : Tendsto (fun w : ℝ => w-i) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  apply Eventually.frequently
  filter_upwards [width.eventually (item i hi m dy),eventually_ge_atTop 0] with w supplied hw

  obtain ⟨A,z,close,cube,tag,lo,up⟩ := supplied
  rw [sub_add_cancel] at cube lo
  have s : Shelf D (shift A i) := shelf_high (l.trans hi) close
  exact ⟨_,z,s,cube,tag,by (set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1 qi2 qi3 qi4 qi5 _ _ _ _ _
                            let q2 := shift A i
                            let q3 := down K q2 m
                            let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                            let q5 := Cash.Proof.pre (down K q2 (n false)) 1 Cash.Proof.eps
                            have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (down K q2 (n false))) q6
                            have q8 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            let q9 := Cash.Proof.pre |q3| 1 Cash.Proof.eps
                            have q10 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                            have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q3|)) (Cash.Proof.normNeg _ _ _ q7 q8) q10
                            have q12 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 q3))
                            have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 (And.left q12)
                            let q14 := Batch.excess z q2 (n false)
                            let q15 := Cash.Proof.pre q14 1 Cash.Proof.eps
                            have q16 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q15)
                            have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 (@Eq.refl Bool true)
                            have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (d K)) (@Cash.Proof.normAtom ℝ q4 q14) q17
                            let q19 : ℝ := Nat.cast (n false)
                            have q20 := Cash.Proof.preB q19 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                            have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
                            have q22 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ _ _ (@Cash.Proof.normAtom ℝ _ _)) q21
                            have q23 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q19 2 Cash.Proof.eps)
                            have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q23) rfl
                            have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 C) q22 q24
                            have q26 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (rexp (-i)) 1 Cash.Proof.eps)
                            have q27 := Cash.Proof.preL C _ _ _ 1 (Cash.Proof.preL q19 _ _ _ 2 q26)
                            have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 (@Eq.refl Bool true)
                            have q29 := Cash.Proof.normMul _ _ _ _ _ q25 (@Cash.Proof.normAtom ℝ q4 (rexp (-i))) q28
                            have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                            have q31 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (max 10 L) 1 Cash.Proof.eps)
                            have q32 := Cash.Proof.preL q19 _ _ _ 2 (Cash.Proof.preL (rexp (-i)) _ _ _ 1 q31)
                            have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q32) rfl
                            have q34 := Cash.Proof.normMul _ _ _ _ _ q29 (@Cash.Proof.normAtom ℝ q4 (max 10 L)) q33
                            let q35 := Cash.Proof.pre C 1 (Cash.Proof.pre q19 2 (Cash.Proof.pre (rexp (-i)) 1 (Cash.Proof.pre (max 10 L) 1 Cash.Proof.eps)))
                            have q36 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q35)
                            have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 (@Eq.refl Bool true)
                            have q38 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (d K)) q34 q37
                            have q39 := @Cash.Proof.normAtom ℝ q4 (envelope K (10 * rexp i))
                            let q40 := Cash.Proof.pre (envelope K (10 * rexp i)) 1 Cash.Proof.eps
                            have q41 := Cash.Proof.preL q19 _ _ _ 2 (@Cash.Proof.epsL ℝ q4 q40)
                            have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 (@Eq.refl Bool true)
                            have q43 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                            have q44 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q43
                            let q45 := Cash.Proof.pre q19 2 q40
                            have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q45) (@Eq.refl Bool true)
                            have q47 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q22 q39 q42) q44 q46
                            have q48 := Cash.Proof.normAdd _ _ _ _ _ q38 (Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) q47) (@Cash.Proof.ajs ℝ _ _ _)
                            have q49 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (down K q2 (n false))) q48 (@Cash.Proof.ajs ℝ _ _ _)
                            have q50 := @Cash.Proof.cLeaf ℝ q4 q45 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                            let q51 := Cash.Proof.pre (d K) 1 q35
                            have q52 := @Cash.Proof.cLeaf ℝ q4 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q53 := Cash.Proof.both _ _ _ _ _ _ _ q50 q52 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                            have q54 := Cash.Proof.both _ _ _ _ _ _ _ q53 q6 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                            have q55 := Cash.Proof.normSub _ _ _ _ _ q18 (Cash.Proof.normNeg _ _ _ q49 q54) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                            have q57 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q58 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|q3|)) q57
                            let q59 := Cash.Proof.leaf ⟨1, 0, 1⟩ q45
                            let q60 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                            have q61 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) q47) q58 (@Cash.Proof.aj ℝ q4 q59 q60)
                            have q62 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q61 (@down_bound _ _ _ _ qi2 qi3 s m)
                            have q63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                            have q64 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 Cash.Proof.eps))
                            have q65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (d K)) q63 q64
                            have q66 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q65 (@d_pos _ _ qi2)
                            have q67 := @Cash.Proof.cLeaf ℝ q4 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            let q68 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
                            have q69 := @Cash.Proof.normNeg ℝ _ q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) q68 (@Cash.Proof.normAtom ℝ q4 q14) q67
                            have q70 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) q68
                            have q71 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q34 q69 q70) up
                            have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q16 rfl
                            let q73 := Cash.Proof.pre (d K) 1 q15
                            let q74 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
                            have q75 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q73) q74
                            have q76 := Cash.Proof.hmul _ _ _ _ _ q66 q71 (Cash.Proof.mulR _ _ _ _ _ _ q72 q37 q75)
                            have q77 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q62 q76 (@Cash.Proof.right0 ℝ _ q74 _ _ _ _ (@Cash.Proof.left0 ℝ _ q59 q60 q74 _ _ (@Cash.Proof.aj ℝ _ q59 q74) (@Cash.Proof.aj ℝ _ _ q60))
                              (@Cash.Proof.aj ℝ _ _ _))
                            have q78 := @Cash.Proof.cLeaf ℝ q4 q45 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                            have q79 := @Cash.Proof.cLeaf ℝ q4 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q80 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 1⟩ q45) (Cash.Proof.leaf ⟨0, 1, 0⟩ q51) q59 q74 Cash.Proof.z Cash.Proof.z Cash.Proof.z q78 q79 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                            have q81 := Cash.Proof.right0 _ _ _ _ _ q80 (@Cash.Proof.azl ℝ q4 q60)
                            have q82 := @Cash.Proof.cLeaf ℝ q4 q73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            let q83 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
                            have q84 := Cash.Proof.left0 _ _ _ _ _ q82 (@Cash.Proof.azl ℝ q4 q83)
                            have q85 := Cash.Proof.both _ _ _ _ _ _ _ q81 q84 (@Cash.Proof.aj ℝ q4 q60 q83)
                            have q88 := fun (q1 : ¬d K * Batch.excess z q2 m ≤ q3 + H) => have q56 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q55 (Cash.Proof.negLE _ _ _ q1) :);
                              have q86 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q56 q77 q85 :); have q87 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q86 (@Cash.Proof.both ℝ _ _ _ q60 q83 _ _ _ q57 q6
                              (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q87 :)
                            exact Classical.byContradiction q88),
    supplied_dev z hw s.ratio cube tag (by (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1 qi2 _ qi3 qi4 _ _ _ _ _
                                            let q2 := Band.ell (shift A i)
                                            let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                            have q5 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                            have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 2) q5
                                            have q7 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre L 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                            have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 L) q6 q7
                                            have q9 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q8 l
                                            have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                            have q11 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q10
                                            have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                            have q13 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre L 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 L) q13
                                            have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (max 10 L)) q14 (@Cash.Proof.ajs ℝ _ _ _)
                                            have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 hi
                                            have q17 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q11 q16 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                            have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                            have q19 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (max 10 L) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (max 10 L)) q19
                                            have q21 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max 10 L) 1 Cash.Proof.eps))
                                            have q24 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                            have q25 := Cash.Proof.both _ _ _ _ _ _ _ q24 q13 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                            have q27 := fun (q3 : ¬-i ≤ 0) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q20 q18 q21) (Cash.Proof.negLE _ _ _ q3) :);
                                              have q23 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q17 q22 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q19 (@Cash.Proof.azr ℝ _ _)) :);
                                              have q26 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q23 q25 :); (Cash.Proof.hfalse q26 :)
                                            have q28 := Iff.mpr (@exp_le_one_iff (-i)) (Classical.byContradiction q27)
                                            let q29 := Cash.Proof.pre (rexp (-i)) 1 Cash.Proof.eps
                                            have q30 := @Cash.Proof.cLeaf ℝ q4 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp (-i))) q30
                                            have q32 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q29)
                                            have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q31 q32
                                            have q34 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q33 q28
                                            have q35 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps)
                                            have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast (n false)) _ _ _ 1 q35) rfl
                                            have q37 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast (n false))) (@Cash.Proof.normAtom ℝ q4 q2) q36
                                            let q38 := Cash.Proof.pre (Nat.cast (n false)) 1 (Cash.Proof.pre q2 1 Cash.Proof.eps)
                                            have q39 := @Cash.Proof.cLeaf ℝ q4 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (baseW K w)) (Cash.Proof.normNeg _ _ _ q37 q39) (@Cash.Proof.aj ℝ _ _ _)
                                            have q41 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q4) q41
                                            have q43 := Cash.Proof.normSub _ _ _ _ _ q40 q42 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                            have q44 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Batch.e z) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q45 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Batch.e z)) q44
                                            have q46 := Cash.Proof.normSub _ _ _ _ _ q43 q45 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                            have q48 := Cash.Proof.normSub _ _ _ _ _ q40 q31 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                            have q49 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (baseW K w) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q50 := @Cash.Proof.cLeaf ℝ q4 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q51 := @Cash.Proof.cLeaf ℝ q4 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q52 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q38) (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) (Cash.Proof.leaf ⟨1, 0, 0⟩ q38) (Cash.Proof.leaf
                                              ⟨1, 0, 0⟩ q29) Cash.Proof.z Cash.Proof.z Cash.Proof.z q50 q51 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                            have q53 := Cash.Proof.both _ _ _ _ _ _ _ q49 q52 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                            have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Batch.e z)) (Cash.Proof.normNeg _ _ _ q48 q53) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _
                                              (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                            have q55 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q54 lo
                                            have q56 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                            have q57 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Batch.e z) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q58 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q29)
                                            have q59 := Cash.Proof.both _ _ _ _ _ _ _ q50 (Cash.Proof.right0 _ _ _ _ _ q57 q58) q58
                                            have q60 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q29)
                                            have q61 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q49 q56) q59 q60
                                            have q63 := fun (q1 : ¬baseW K w - Nat.cast m * q2 - 1 ≤ Batch.e z) => have q47 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q46 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                              have q62 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q34 (Cash.Proof.hadd _ _ _ _ _ q47 q55 q61) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q41 q51 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :);
                                              (Cash.Proof.hfalse q62 :)
                                            exact Classical.byContradiction q63)) ht cap⟩

end OAI.NumberTheory.RankCircuits.DES
