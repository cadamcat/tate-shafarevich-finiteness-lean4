-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Peel

/-! Dyadic decay bounds. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta


open Real Set Filter

variable {K : Type*} [Field K] [NumberField K]
variable (w : Spectrum K)

namespace Spectrum

def h := 1 + ‖w.z‖
def mass := 1 / (‖w.z‖ * ‖1-w.z‖)

lemma h_one : 1 ≤ w.h := by unfold h; simp
lemma h_pos : 0 < w.h := lt_of_lt_of_le zero_lt_one w.h_one

variable [IsGalois ℚ K]

lemma one_sub_ne : 1 - w.z ≠ 0 :=
  sub_ne_zero.mpr (fun e ↦ (by simpa [← e] using w.strip.2))

lemma mass_pos : 0 < w.mass :=
  one_div_pos.mpr (mul_pos (norm_pos_iff.mpr w.ne) (norm_pos_iff.mpr w.one_sub_ne))

end Spectrum

variable (K) [IsGalois ℚ K]

lemma mass_bound : ∃ B : ℝ, 0 < B ∧ ∀ w : Spectrum K, w.mass * w.h ^ 2 ≤ B := by
  obtain ⟨B,hB⟩ := ((spectrum_finite K 1).image (fun w ↦ w.mass * w.h ^ 2)).bddAbove
  refine ⟨max B 8, by (set_option backward.isDefEq.respectTransparency false in
                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                       have q4 := @Cash.Rules.max_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) B 8
                       have q7 := fun (q1 : ¬0 < max B 8) => have q3 : ((max B 8) : ℝ) ≤ 0 := ((not_lt.mp q1) :); have q5 : (8 : ℝ) ≤ (max B 8) := ((And.left (And.right q4)) :); (lt_irrefl _ (by linear_combination q3 + q5 : (0 : ℝ) < 0) :)
                       exact Classical.byContradiction q7), fun w ↦ ?_⟩
  by_cases hw : ‖w.z‖ ≤ 2^1
  · exact (hB ⟨w,hw,rfl⟩).trans (le_max_left ..)
  apply le_sup_of_le_right
  rw [Spectrum.mass, one_div, inv_mul_le_iff₀ (by have := w.ne; have := w.one_sub_ne; positivity)]
  have ht := norm_sub_norm_le w.z 1
  rw [norm_sub_rev, norm_one] at ht
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _
   let q2 := ‖Spectrum.z w‖
   let q3 := ‖1 - Spectrum.z w‖
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q6 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q7 := @Cash.Proof.hmul _ q5 _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) q6
   have q8 := @Cash.Proof.normPowOne _ q5 _ _ (@Cash.Proof.normNat ℝ q5 2)
   have q9 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   let q10 := Cash.Proof.pre q2 (nat_lit 1) Cash.Proof.eps
   let q11 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q10
   have q12 := @Cash.Proof.ajs ℝ q5 q11 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
   have q13 := @Cash.Proof.normSub _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normNeg _ q5 _ _ _ q8 q9) q12
   have q14 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.gt _ _ _ q13 (Cash.Proof.negLE _ _ _ hw)
   have q15 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨3, 0, 0⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) rfl
   have q16 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q11
   have q17 := @Cash.Proof.right0 ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q11 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
     ⟨1, 0, 0⟩ Cash.Proof.eps) q11) q15 q16
   have q18 := @Cash.Proof.hadd _ q5 Cash.Proof.Kind.gt _ _ _ _ q7 q14 q17
   have q19 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q20 := @Cash.Proof.normNeg _ q5 _ _ _ (@Cash.Proof.normOne ℝ q5) q19
   have q21 := @Cash.Proof.ajs ℝ q5 q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q22 := @Cash.Proof.normSub ℝ q5 q2 1 q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q11) (@Cash.Proof.normAtom ℝ q5 q2) q20 q21
   have q23 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q24 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q25 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   let q26 := Cash.Proof.pre q3 (nat_lit 1) Cash.Proof.eps
   let q27 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q26
   have q28 := @Cash.Proof.ajs ℝ q5 q27 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q29 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q27) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
   have q30 := @Cash.Proof.normSub _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normNeg _ q5 _ _ _ q22 q25) (@Cash.Proof.right0 _ q5 _ _ _ _ _ q28 q29)
   have q31 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ q30 ht
   have q32 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q10) rfl
   have q33 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q34 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q26) (@Eq.refl Bool true)
   have q35 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q27
   have q36 := @Cash.Proof.mulR ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q27 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q27 (Cash.Proof.node (Cash.Proof.leaf
     ⟨1, 0, 0⟩ Cash.Proof.eps) q27) q33 q34 q35
   have q37 := @Cash.Proof.preB _ q5 q2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q38 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q37 rfl
   have q39 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q10) rfl
   have q40 := @Cash.Proof.preL _ q5 q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q26)
   have q41 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 (@Eq.refl Bool true)
   let q42 := Cash.Proof.pre q2 (nat_lit 1) q26
   let q43 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q42
   have q44 := @Cash.Proof.mulR _ q5 _ _ _ _ _ _ q39 q41 (@Cash.Proof.ajs ℝ q5 q11 q43)
   let q45 := Cash.Proof.pre q2 (nat_lit 2) Cash.Proof.eps
   let q46 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q45
   have q47 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.node q43 q11) q46
   let q48 := Cash.Proof.node q27 q46
   have q49 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q48
   have q50 := @Cash.Proof.left1 _ q5 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q27 q46) q49
   have q51 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q52 := @Cash.Proof.right1 ℝ q5 q43 q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) Cash.Proof.z q43 q51 (@Cash.Proof.azr ℝ q5 q43)
   have q53 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q48) q43
   have q54 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ (@Cash.Proof.mulR _ q5 _ _ _ _ _ _ q36 q32 q29) (@Cash.Proof.mulR _ q5 _ _ _ _ _ _ q44 q38 q47) (@Cash.Proof.both _ q5 _ _ _ _ _ _ _ q50 q52 q53)
   have q55 := @Cash.Proof.hmul _ q5 Cash.Proof.Kind.gt _ _ _ _ q18 q31 q54
   have q56 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) (@Cash.Proof.epsR ℝ q5 q10) rfl
   have q57 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q58 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q26) (@Eq.refl Bool true)
   let q59 := Cash.Proof.leaf { p := nat_lit 6, n := nat_lit 0, d := nat_lit 0 } q26
   have q60 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨6, 0, 0⟩ Cash.Proof.eps) q59
   have q61 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨6, 0, 0⟩ Cash.Proof.eps) q59) (Cash.Proof.leaf ⟨0, 6, 0⟩ q10)
   have q62 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ (@Cash.Proof.mulL _ q5 _ _ _ _ _ _ q57 q58 q60) q56 q61
   have q63 := @Cash.Proof.hmul _ q5 _ _ _ _ _ q31 (@Cash.Proof.hpos ℝ q5 (⟨6, 0, 0⟩) rfl) q62
   have q64 := @Cash.Proof.normAdd _ q5 _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.normAtom ℝ q5 q2) q16
   have q65 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q10) rfl
   have q66 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
   let q67 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q45
   have q68 := @Cash.Proof.mulR _ q5 _ _ _ _ _ _ q39 q66 (@Cash.Proof.ajs ℝ q5 q11 q67)
   have q69 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q67
   have q70 := @Cash.Proof.aLeaf ℝ q5 q10 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q71 := Cash.Proof.node (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } Cash.Proof.eps) q67
   let q72 := Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q10
   have q73 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q69 q70 (@Cash.Proof.aj ℝ q5 q71 q72)
   have q74 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ (@Cash.Proof.mulR _ q5 _ _ _ _ _ _ q33 q65 q16) q68 q73
   have q75 := @Cash.Proof.powDouble _ q5 _ _ _ _ (@Cash.Proof.normPowOne _ q5 _ _ q64) q74
   have q76 := @Cash.Proof.cLeaf ℝ q5 q42 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q77 := @Cash.Proof.normMul _ q5 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 q3) q41
   have q78 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q42) (@Eq.refl Bool true)
   have q79 := @Cash.Proof.normMul ℝ q5 (q2 * q3) 8 q43 (Cash.Proof.leaf ⟨8, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨8, 0, 0⟩ q42) q77 (@Cash.Proof.normNat ℝ q5 8) q78
   let q80 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 8, d := nat_lit 0 } q42
   have q81 := @Cash.Proof.aj ℝ q5 q71 (Cash.Proof.node q80 q72)
   have q82 := @Cash.Proof.left1 _ q5 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q72 q80) q81
   have q83 := @Cash.Proof.normSub _ q5 (Spectrum.h w ^ 2 :) _ _ _ _ q75 (@Cash.Proof.normNeg _ q5 _ _ _ q79 q76) q82
   have q85 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) rfl
   let q86 := Cash.Proof.node q59 q67
   have q87 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps) q86
   have q88 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q85 (@Cash.Proof.aj ℝ q5 q59 q67) q87
   have q89 := @Cash.Proof.aLeaf ℝ q5 q10 (⟨0, 6, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q90 := @Cash.Proof.aj ℝ q5 q80 (Cash.Proof.leaf ⟨0, 4, 0⟩ q10)
   have q91 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨7, 0, 0⟩ Cash.Proof.eps) q86) (Cash.Proof.node q80 (Cash.Proof.leaf ⟨0, 4, 0⟩ q10))
   have q92 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q88 (@Cash.Proof.right1 _ q5 _ _ _ _ _ q89 q90) q91
   have q94 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q95 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q27
   have q96 := @Cash.Proof.right0 ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q27 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps) q27) q94 q95
   have q97 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q27) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
   have q98 := @Cash.Proof.hadd _ q5 _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) q31 (@Cash.Proof.right0 _ q5 _ _ _ _ _ q96 q97)
   have q99 := @Cash.Proof.left0 ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q27 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) Cash.Proof.z q27 q9 (@Cash.Proof.azl ℝ q5 q27)
   have q100 := @Cash.Proof.both ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q27) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q11 q27 Cash.Proof.z q27 q99 q51 (@Cash.Proof.azr ℝ q5 q27)
   have q101 := @Cash.Proof.hadd _ q5 Cash.Proof.Kind.gt _ _ _ _ q98 q14 q100
   have q102 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   have q103 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q11
   have q104 := @Cash.Proof.right0 ℝ q5 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1, 0⟩ Cash.Proof.eps) q11) q102 q103
   have q105 := @Cash.Proof.hadd _ q5 _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) q14 q104
   have q106 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q26) rfl
   let q107 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q26
   have q108 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q106 q41 (@Cash.Proof.aj ℝ q5 q107 q43)
   have q109 := @Cash.Proof.hmul _ q5 Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q105 q101 q108
   have q110 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 1, 0⟩) (⟨7, 0, 0⟩) (⟨0, 7, 0⟩) (@Cash.Proof.epsR ℝ q5 q26) rfl
   have q111 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) (⟨7, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q42) rfl
   let q112 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 7, d := nat_lit 0 } q26
   let q113 := Cash.Proof.leaf { p := nat_lit 7, n := nat_lit 0, d := nat_lit 0 } q42
   have q114 := @Cash.Proof.mulL _ q5 _ _ _ _ _ _ q110 q111 (@Cash.Proof.aj ℝ q5 q112 q113)
   have q115 := @Cash.Proof.hmul _ q5 Cash.Proof.Kind.gt _ _ _ _ q109 (@Cash.Proof.hpos ℝ q5 (⟨7, 0, 0⟩) rfl) q114
   have q116 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q117 := @Cash.Proof.mLeaf _ q5 _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q10) rfl
   let q118 := Cash.Proof.leaf { p := nat_lit 4, n := nat_lit 0, d := nat_lit 0 } q10
   have q119 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 8, 0⟩ Cash.Proof.eps) q118
   have q120 := @Cash.Proof.hmul _ q5 _ _ _ _ _ q14 (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.mulL _ q5 _ _ _ _ _ _ q116 q117 q119)
   have q121 := @Cash.Proof.ajs ℝ q5 q112 (Cash.Proof.leaf ⟨0, 8, 0⟩ Cash.Proof.eps)
   have q122 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ Cash.Proof.eps) q112) (Cash.Proof.node q113 q118)
   have q123 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q121 (@Cash.Proof.aj ℝ q5 q113 q118) q122
   have q124 := @Cash.Proof.hadd _ q5 Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q115 q120 q123
   have q125 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨7, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 1, 0⟩) rfl
   have q126 := @Cash.Proof.aLeaf ℝ q5 q26 (⟨6, 0, 0⟩) (⟨0, 7, 0⟩) (⟨0, 1, 0⟩) rfl
   let q127 := Cash.Proof.node q107 q67
   have q128 := @Cash.Proof.left0 ℝ q5 q59 q67 q112 q107 q127 q126 (@Cash.Proof.aj ℝ q5 q107 q67)
   have q129 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q127
   have q130 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q125 q128 q129
   have q131 := @Cash.Proof.aLeaf ℝ q5 q42 (⟨0, 8, 0⟩) (⟨7, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q132 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   let q133 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q42
   have q134 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q131 q132 (@Cash.Proof.azr ℝ q5 q133)
   have q135 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q127) q133
   have q136 := @Cash.Proof.both _ q5 _ _ _ _ _ _ _ q130 q134 q135
   have q138 := @Cash.Proof.cLeaf ℝ q5 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q139 := @Cash.Proof.cLeaf ℝ q5 q45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q140 := @Cash.Proof.both ℝ q5 q27 q46 q107 q67 Cash.Proof.z Cash.Proof.z Cash.Proof.z q138 q139 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q141 := @Cash.Proof.both ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q48 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q127 Cash.Proof.z Cash.Proof.z Cash.Proof.z q19 q140 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q142 := @Cash.Proof.cLeaf ℝ q5 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q143 := @Cash.Proof.both ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q48) q43 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q127) q133 Cash.Proof.z Cash.Proof.z Cash.Proof.z q141 q142
     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q145 := fun (q1 : (¬Spectrum.h w ^ 2 ≤ q2 * q3 * 8 :)) => have q84 := (@Cash.Proof.certify _ q5 Cash.Proof.Kind.gt _ _ _ q83 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q93 := (@Cash.Proof.hadd _ q5 Cash.Proof.Kind.ge _ _ _ _ q63 q84 q92 :); have q137 := (@Cash.Proof.hadd _ q5 Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q93 q124 q136 :);
     have q144 := (@Cash.Proof.hadd _ q5 Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q55 q137 q143 :); (@Cash.Proof.hfalse _ q5 q144 :)
   exact Classical.byContradiction q145)

private lemma gap {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    a ≤ 4 * (1 - (2:ℝ)^(-a)) := by
  rw [rpow_neg (by norm_num)]
  have h₁ : (2:ℝ)^a ≤ 2 := (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha').trans
    (rpow_one _).le
  have h₂ : log 2 * a + 1 ≤ (2:ℝ)^a := by
    rw [rpow_def_of_pos (by norm_num)]
    exact add_one_le_exp _
  have h₃ : a * 2^a ≤ 4 * (2^a - 1) := by (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                           have q9 := fun (q1 : (¬a * 2 ^ a ≤ 4 * (2 ^ a - 1) :)) => have q4 : (0.6931471803 : ℝ) < (log 2) := ((by exact_mod_cast log_two_gt_d9) :);
                                             have q5 : (0.6931471803 : ℝ) < (log 2) := ((by exact_mod_cast log_two_gt_d9) :); have q6 : (((4 * (2 ^ a - 1) : ℝ) :) : ℝ) < (a * 2 ^ a :) := ((not_le.mp q1) :);
                                             have q7 : (0.6931471803 : ℝ) < (log 2) := ((by exact_mod_cast log_two_gt_d9) :);
                                             (lt_irrefl _ (by linear_combination (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (mul_pos (add_pos (mul_pos (by norm_num : (0 : ℝ) < (6931471803 / 10000000000)) (by norm_num : (0 : ℝ) < 1))
                                                                (sub_pos.mpr q4)) (sub_pos.mpr ha)) (sub_nonneg.mpr h₂))) (sub_nonneg.mpr ha')) + 3 * h₂ + (10794415409 / 2500000000) * (mul_pos (add_pos_of_pos_of_nonneg (mul_pos
                                                                (by norm_num : (0 : ℝ) < (3 / 4)) (by norm_num : (0 : ℝ) < 1)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 4)) (sub_nonneg.mpr ha'))) (add_pos_of_pos_of_nonneg (mul_pos (add_pos
                                                                (mul_pos (by norm_num : (0 : ℝ) < (6931471803 / 10000000000)) (by norm_num : (0 : ℝ) < 1)) (sub_pos.mpr q5)) (sub_pos.mpr ha))
                                                                (sub_nonneg.mpr h₂))) + (20794415409 / 10000000000) * q6 + 3 * (mul_pos (sub_pos.mpr ha) (sub_pos.mpr q7)) : (0 : ℝ) < 0) :)
                                           exact Classical.byContradiction q9)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^a)
  rwa [mul_assoc, sub_mul, one_mul, inv_mul_cancel₀ (by positivity)]

set_option maxHeartbeats 4000000 in
lemma weighted_mass :
    ∃ D : ℝ, 0 < D ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
      ∀ S : Finset (Spectrum K), ∑ w ∈ S, w.mass * w.h ^ (1-a) ≤ D / a^2 := by
  obtain ⟨B,hB,hb⟩ := mass_bound K
  obtain ⟨C,hC,hc⟩ := packet_card K
  let F := 4 * C * B
  have hF : 0 < F := by unfold F; positivity
  refine ⟨F * 16, by positivity, fun a ha ha' S ↦ ?_⟩
  let r := (2:ℝ)^(-a)
  have hr : 0 < r := by unfold r; positivity
  have hg : a ≤ 4*(1-r) := gap ha ha'
  have block (n : ℕ) (T : Finset (Spectrum K)) (lo : ∀ w ∈ T, 2^n ≤ w.h)
      (hi : ∀ w ∈ T, w.h < 2^(n+1)) :
      ∑ w ∈ T, w.mass * w.h ^ (1-a) ≤ F * ((n+1 : ℝ)*r^n) := by
    have hT : T ⊆ packet K (n+1) :=
      fun w hw ↦ mem_packet.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1 qi2 _
                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     have q6 := fun (q1 : (¬‖Spectrum.z w‖ ≤ 2 ^ (n + 1) :)) => have q3 : ((1 + ‖Spectrum.z w‖) : ℝ) < (2 ^ (n + 1) :) := ((by exact_mod_cast (hi _ hw)) :);
                                       have q4 : ((2 ^ (n + 1) :) : ℝ) < (‖Spectrum.z w‖) := ((by exact_mod_cast (not_le.mp q1)) :); (lt_irrefl _ (by linear_combination q3 + q4 : (0 : ℝ) < 0) :)
                                     exact Classical.byContradiction q6))
    have hcard := (Nat.cast_le.mpr (Finset.card_le_card hT)).trans (hc (n+1))
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^n)
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ _w ∈ T, B * r^n := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        have hrw : w.h ^ (-a) ≤ r^n := by
          rw [show r^n = ((2:ℝ)^n)^(-a) by
            rw [← rpow_natCast_mul (by norm_num), mul_comm, rpow_mul_natCast (by norm_num)]]
          exact rpow_le_rpow_of_nonpos (by positivity) (lo w hw) (by (set_option backward.isDefEq.respectTransparency false in
                                                                      have q4 := fun (q1 : ¬-a ≤ 0) => have q2 : (0 : ℝ) < (-a) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination ha + q2 : (0 : ℝ) < 0) :)
                                                                      exact Classical.byContradiction q4))
        rw [sub_eq_add_neg, rpow_add w.h_pos, rpow_one]
        (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1 qi2 qi3
         let q2 := Spectrum.mass w
         let q3 := Spectrum.h w
         let q4 := q3 ^ (-a)
         have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
         have q7 := @Cash.Proof.certify _ q6 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
           (@Cash.Proof.azr ℝ _ _)) (@Spectrum.mass_pos _ _ qi2 w qi3)
         have q10 := fun (q8 : (@LT.lt ℝ _ 0 (2 ^ n) :)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
           (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q8
         have q12 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
         have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 2) q12
         have q14 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
         have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q13 q14
         have q17 := fun (q11 : @LE.le ℝ _ 2 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 q11
         have q18 := And.left (And.right (@Cash.Rules.powFacts ℝ q6 2 n))
         have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
         have q21 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q20
         have q22 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have q24 := fun (q19 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.ge (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } Cash.Proof.eps)) => have q23 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q19 q21 q22 :);
           (Cash.Proof.hfalse q23 :)
         let q25 : ℝ := Cash.Proof.pre (2 ^ n) 1 Cash.Proof.eps
         have q26 := @Cash.Proof.cLeaf ℝ q6 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 ((2 ^ n : ℝ) :)) q26
         have q28 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q25)
         have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q27 q28
         have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q29 (lo _ hw)
         have q31 := Cash.Proof.hadd _ _ _ _ _ (Or.resolve_right (Or.imp q10 q17 q18) q24) q30 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q26 (@Cash.Proof.azl ℝ _ _))
         have q32 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
         have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
         have q34 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q31 q31 q33
         have q35 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre q3 2 Cash.Proof.eps)
         have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q35) rfl
         have q37 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q7 q34 q36
         have q38 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 q3)
         have q39 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (Cash.Proof.powDouble _ _ _ _ q38 q33) q36
         have q40 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q2 1 (Cash.Proof.pre q3 2 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 B) (Cash.Proof.normNeg _ _ _ q39 q40) (@Cash.Proof.ajs ℝ _ _ _)
         have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q41 (hb w)
         have q43 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q37 q42 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q40 (@Cash.Proof.azl ℝ _ _))
         let q44 := Cash.Proof.pre q4 1 Cash.Proof.eps
         have q45 := @Cash.Proof.cLeaf ℝ q6 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q45
         let q47 := Cash.Proof.pre (r ^ n) 1 Cash.Proof.eps
         have q48 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q47) (Cash.Proof.leaf ⟨0, 1, 0⟩ q44)
         have q49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (r ^ n :)) q46 q48
         have q50 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q49 hrw
         have q51 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q47)
         have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
         have q53 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q44)
         have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q53 rfl
         let q55 := Cash.Proof.pre B 1 q47
         let q56 := Cash.Proof.pre B 1 q44
         have q57 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q55) (Cash.Proof.leaf ⟨0, 1, 0⟩ q56)
         have q58 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q43 q50 (Cash.Proof.mulR _ _ _ _ _ _ q52 q54 q57)
         have q59 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
           (rpow_pos_of_pos (@Spectrum.h_pos _ _ qi2 w) (-a))
         have q60 := Cash.Proof.preR q3 _ _ _ 2 (@Cash.Proof.epsR ℝ q6 q44)
         have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q2 _ _ _ 1 q60) (@Eq.refl Bool true)
         have q62 := Cash.Proof.preR B _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q44)
         have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 rfl
         let q64 := Cash.Proof.pre q2 1 (Cash.Proof.pre q3 2 q44)
         have q65 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q64) (Cash.Proof.leaf ⟨1, 0, 0⟩ q56)
         have q66 := Cash.Proof.hmul _ _ _ _ _ q59 q42 (Cash.Proof.mulR _ _ _ _ _ _ q61 q63 q65)
         have q67 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q44)
         have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
         have q69 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q31 q59 q68
         have q70 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 (Cash.Proof.pre q3 1 q44))
         have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 (@Eq.refl Bool true)
         have q72 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q7 q69 q71
         have q73 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q25)
         have q74 := Cash.Proof.preL q2 _ _ _ 1 (Cash.Proof.preL q3 _ _ _ 1 q73)
         have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q74 rfl
         have q76 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsR ℝ q6 q44)
         have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q76) (@Eq.refl Bool true)
         let q78 := Cash.Proof.pre q2 1 (Cash.Proof.pre q3 1 (Cash.Proof.pre q4 1 q25))
         have q79 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q78) (Cash.Proof.leaf ⟨1, 0, 0⟩ q64)
         have q80 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q72 q30 (Cash.Proof.mulR _ _ _ _ _ _ q75 q77 q79)
         have q81 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normMul ℝ _ q3 q4 _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ q6 q4) q68) q71
         have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
         have q83 := Cash.Proof.normMul _ _ _ _ _ q81 (@Cash.Proof.normAtom ℝ q6 ((2 ^ n : ℝ) :)) q82
         have q84 := @Cash.Proof.cLeaf ℝ q6 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q85 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ B _ _ _ _ (@Cash.Proof.normAtom ℝ q6 B) (@Cash.Proof.normAtom ℝ q6 (r ^ n :)) q52) q84
         have q86 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q78) (Cash.Proof.leaf ⟨0, 1, 0⟩ q55)
         have q91 := fun (q1 : (¬q2 * (q3 * q4) * 2 ^ n ≤ B * r ^ n :)) => have q87 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q83 q85 q86) (@Cash.Proof.negLE ℝ _ _ _ q1) :);
           have q88 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q80 q87 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q78 _ _ (@Eq.refl Bool true)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) :);
           have q89 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q66 q88 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q64 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _))
           (@Cash.Proof.aj ℝ _ _ _)) :); have q90 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q58 q89 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q56 _ _ (@Eq.refl Bool true)) q84
           (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q90 :)
         exact Classical.byContradiction q91)
      _ = (T.card:ℝ) * (B * r^n) := by simp
      _ ≤ _ := by
        have hh : (T.card:ℝ) ≤ 4*C*(n+1)*2^n := by (set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qi1 qi2 _
                                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                    have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                    have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                    let q6 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
                                                    have q7 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                                                    have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast n)) q5 q7
                                                    have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (@Cash.Rules.natNonneg ℝ q4 n)
                                                    have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                    have q11 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps))
                                                    have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 C) q10 q11
                                                    have q13 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 hC
                                                    have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
                                                    have q15 := Cash.Proof.hmul _ _ _ _ _ q9 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q14
                                                    have q16 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q6)
                                                    have q17 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) q15 q16
                                                    have q20 := fun (q18 : (@LT.lt ℝ _ 0 (2 ^ n) :)) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q5
                                                      (@Cash.Proof.azr ℝ _ _)) q18
                                                    have q22 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                    have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 2) q22
                                                    have q24 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                                    have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q23 q24
                                                    have q27 := fun (q21 : @LE.le ℝ _ 2 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 q21
                                                    have q28 := And.left (And.right (@Cash.Rules.powFacts ℝ q4 2 n))
                                                    have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                    have q31 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q30
                                                    have q32 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                    have q34 := fun (q29 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.ge (Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } Cash.Proof.eps)) =>
                                                      have q33 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q29 q31 q32 :); (Cash.Proof.hfalse q33 :)
                                                    let q35 : ℝ := Cash.Proof.pre (2 ^ n) 1 Cash.Proof.eps
                                                    have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q35) rfl
                                                    have q37 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q35)
                                                    have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q37 rfl
                                                    let q39 := Cash.Proof.pre (Nat.cast n) 1 q35
                                                    have q40 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) (Cash.Proof.leaf ⟨1, 0, 1⟩ q39)
                                                    have q41 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q17 (Or.resolve_right (Or.imp q20 q27 q28) q34) (Cash.Proof.mulL _ _ _ _ _ _ q36 q38 q40)
                                                    have q42 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q35)
                                                    have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
                                                    have q44 := @Cash.Proof.preL ℝ _ C Cash.Proof.eps q39 q39 1 (@Cash.Proof.epsL ℝ q4 q39)
                                                    have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q44 (@Eq.refl Bool true)
                                                    let q46 := Cash.Proof.pre C 1 q35
                                                    let q47 := Cash.Proof.pre C 1 q39
                                                    have q48 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q46) (Cash.Proof.leaf ⟨1, 0, 1⟩ q47)
                                                    have q49 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q13 q41 (Cash.Proof.mulR _ _ _ _ _ _ q43 q45 q48)
                                                    have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q47) (@Eq.refl Bool true)
                                                    have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q46) (@Eq.refl Bool true)
                                                    let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ q47
                                                    let q53 := Cash.Proof.leaf ⟨2, 0, 0⟩ q46
                                                    have q54 := Cash.Proof.mulL _ _ _ _ _ _ q50 q51 (@Cash.Proof.aj ℝ q4 q52 q53)
                                                    have q55 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q49 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q54
                                                    have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preR C _ _ _ 1 q37) rfl
                                                    have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ C q6 q39 _ 1 (@Cash.Proof.preB ℝ _ _ _ q35 q35 1 1 (@Cash.Proof.epsL ℝ q4 q35))) rfl
                                                    let q58 := Cash.Proof.pre C 1 (Cash.Proof.pre (Nat.cast n) 2 q35)
                                                    let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
                                                    let q60 := Cash.Proof.leaf ⟨2, 0, 0⟩ q47
                                                    have q61 := Cash.Proof.mulR _ _ _ _ _ _ q57 q56 (@Cash.Proof.ajs ℝ q4 q59 q60)
                                                    have q62 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q9 q55 q61
                                                    have q63 := Eq.trans (@Cash.Rules.castNatAdd ℝ q4 n 1) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast n)) (@Cash.Proof.normNat ℝ _ 1) (@Cash.Proof.ajs ℝ _ _ _))
                                                    have q64 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                    have q65 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                                                    have q66 := Cash.Proof.normAdd _ _ _ _ _ q63 (@Cash.Proof.normOne ℝ q4) (Cash.Proof.left0 _ _ _ _ _ q64 q65)
                                                    have q67 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q4 2)
                                                    have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q35) rfl
                                                    have q69 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ((2 ^ n : ℝ) :)) q67 q68
                                                    have q70 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q35) rfl
                                                    have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q37 rfl
                                                    have q72 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨4, 0, 0⟩ q35) (Cash.Proof.leaf ⟨2, 0, 0⟩ q39)
                                                    have q73 := Cash.Proof.normMul _ _ _ _ _ q66 (Eq.trans (@Cash.Rules.powAdd ℝ q4 2 n 1) q69) (Cash.Proof.mulL _ _ _ _ _ _ q70 q71 q72)
                                                    have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q42 rfl
                                                    have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q44 rfl
                                                    let q76 := Cash.Proof.leaf ⟨4, 0, 0⟩ q46
                                                    have q77 := Cash.Proof.mulR _ _ _ _ _ _ q74 q75 (@Cash.Proof.ajs ℝ q4 q76 q60)
                                                    have q78 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 C) q73 q77
                                                    have q79 := @Cash.Proof.normAtom ℝ q4 (Nat.cast (Finset.card T))
                                                    let q80 : ℝ := Cash.Proof.pre (Nat.cast (Finset.card T)) 1 Cash.Proof.eps
                                                    have q81 := @Cash.Proof.cLeaf ℝ q4 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    let q82 := Cash.Proof.leaf ⟨0, 1, 0⟩ q80
                                                    have q83 := @Cash.Proof.aj ℝ q4 q60 (Cash.Proof.node q76 q82)
                                                    have q84 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q76 q82) q83
                                                    have q85 := Cash.Proof.normSub _ _ _ _ _ q78 (Cash.Proof.normNeg _ _ _ q79 q81) q84
                                                    have q86 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q85 hcard
                                                    have q87 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q47) rfl
                                                    have q88 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q46) rfl
                                                    have q89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q80) rfl
                                                    let q90 := Cash.Proof.leaf ⟨0, 1, 1⟩ q80
                                                    have q91 := Cash.Proof.mulL _ _ _ _ _ _ q88 q89 (@Cash.Proof.aj ℝ q4 q53 q90)
                                                    have q92 := @Cash.Proof.aj ℝ q4 q52 (Cash.Proof.node q53 q90)
                                                    have q93 := Cash.Proof.hmul _ _ _ _ _ q86 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q87 q91 q92)
                                                    have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q47) (@Eq.refl Bool true)
                                                    have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q46) (@Eq.refl Bool true)
                                                    have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q4 q80) rfl
                                                    have q97 := @Cash.Proof.mulR ℝ _ q53 q90 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q53 q90 (Cash.Proof.node q53 q90) q95 q96 (@Cash.Proof.aj ℝ q4 q53 q90)
                                                    have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.preR ℝ _ C q6 q39 _ 1 (@Cash.Proof.preB ℝ _ _ _ q35 q35 1 1 (@Cash.Proof.epsL ℝ q4 q35))) rfl
                                                    have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR C _ _ _ 1 q37) rfl
                                                    have q100 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q80)
                                                    have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 3⟩) q100 rfl
                                                    let q102 := Cash.Proof.pre (Nat.cast n) 1 q80
                                                    let q103 := Cash.Proof.leaf ⟨0, 1, 3⟩ q102
                                                    have q104 := Cash.Proof.mulR _ _ _ _ _ _ q99 q101 (@Cash.Proof.aj ℝ q4 q52 q103)
                                                    let q105 := Cash.Proof.leaf ⟨1, 0, 1⟩ q58
                                                    have q106 := @Cash.Proof.ajs ℝ q4 q105 (Cash.Proof.node q52 q103)
                                                    have q107 := @Cash.Proof.aLeaf ℝ q4 q47 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                    have q108 := @Cash.Proof.right0 ℝ _ q52 q103 q52 q60 (Cash.Proof.node q60 q103) q107 (@Cash.Proof.aj ℝ q4 q60 q103)
                                                    let q109 := Cash.Proof.node q90 q105
                                                    have q110 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q90 q105) (@Cash.Proof.aj ℝ q4 q53 q109)
                                                    have q111 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q60 q103) (Cash.Proof.node q53 q109)
                                                    have q112 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q94 q97 q92) (Cash.Proof.mulR _ _ _ _ _ _ q98 q104 q106) (Cash.Proof.both _ _ _ _ _ _ _ q108 q110 q111)
                                                    have q113 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q17 q93 q112
                                                    have q114 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q46) rfl
                                                    have q115 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q80) rfl
                                                    have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q58) (@Eq.refl Bool true)
                                                    let q117 := Cash.Proof.node q82 q59
                                                    have q118 := @Cash.Proof.mulL ℝ _ q90 q105 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q82 q59 q117 q115 q116 (@Cash.Proof.aj ℝ q4 q82 q59)
                                                    have q119 := Cash.Proof.mulL _ _ _ _ _ _ q114 q118 (@Cash.Proof.aj ℝ q4 q76 q117)
                                                    have q120 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q47) rfl
                                                    have q121 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q102) (@Eq.refl Bool true)
                                                    let q122 := Cash.Proof.leaf ⟨4, 0, 0⟩ q47
                                                    let q123 := Cash.Proof.leaf ⟨0, 1, 1⟩ q102
                                                    have q124 := Cash.Proof.mulL _ _ _ _ _ _ q120 q121 (@Cash.Proof.aj ℝ q4 q122 q123)
                                                    have q125 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q122 q123) (Cash.Proof.node q76 q117)
                                                    have q126 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q113 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q124 q119 q125)
                                                    have q127 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre C 1 Cash.Proof.eps)
                                                    have q128 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q127 rfl
                                                    have q129 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 4) (@Cash.Proof.normAtom ℝ q4 C) q128
                                                    have q130 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre C 1 Cash.Proof.eps)
                                                    have q131 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q130 rfl
                                                    have q132 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q6)
                                                    have q133 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q132 rfl
                                                    have q134 := Cash.Proof.mulR _ _ _ _ _ _ q131 q133 (@Cash.Proof.ajs ℝ _ _ _)
                                                    have q135 := Cash.Proof.normMul _ _ _ _ _ q129 (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast n)) (@Cash.Proof.normOne ℝ q4) (@Cash.Proof.ajs ℝ _ _ _)) q134
                                                    have q136 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q37) rfl
                                                    have q137 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q42 rfl
                                                    have q138 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre C 1 q6)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                      ⟨1, 0, 0⟩ q35) q122 q76 (Cash.Proof.node q122 q76) q136 q137 (@Cash.Proof.aj ℝ q4 q122 q76)
                                                    have q139 := Cash.Proof.normMul _ _ _ _ _ q135 (@Cash.Proof.normAtom ℝ q4 ((2 ^ n : ℝ) :)) q138
                                                    have q140 := @Cash.Proof.cLeaf ℝ q4 q47 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                    have q141 := @Cash.Proof.cLeaf ℝ q4 q46 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                    let q142 := Cash.Proof.leaf ⟨0, 4, 0⟩ q46
                                                    have q143 := @Cash.Proof.both ℝ _ q122 q76 (Cash.Proof.leaf ⟨0, 4, 0⟩ q47) q142 Cash.Proof.z Cash.Proof.z Cash.Proof.z q140 q141 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                    have q144 := Cash.Proof.normSub _ _ _ _ _ q79 (Cash.Proof.normNeg _ _ _ q139 q143) (@Cash.Proof.right1 ℝ _ _ q142 _ _ _ (@Cash.Proof.ajs ℝ _ _ q142) (@Cash.Proof.aj ℝ _ _ _))
                                                    have q146 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q47) rfl
                                                    have q147 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q46) rfl
                                                    have q148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q4 q80) rfl
                                                    let q149 := Cash.Proof.leaf ⟨0, 1, 0⟩ q46
                                                    let q150 := Cash.Proof.leaf ⟨1, 0, 3⟩ q80
                                                    have q151 := Cash.Proof.mulL _ _ _ _ _ _ q147 q148 (@Cash.Proof.aj ℝ q4 q149 q150)
                                                    have q152 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q47) (Cash.Proof.node q149 q150)
                                                    have q154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.preR ℝ _ C q6 q39 _ 1 (@Cash.Proof.preB ℝ _ _ _ q35 q35 1 1 (@Cash.Proof.epsL ℝ q4 q35))) rfl
                                                    have q155 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (Cash.Proof.preR C _ _ _ 1 q37) rfl
                                                    have q156 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 3⟩) (⟨1, 0, 7⟩) q100 rfl
                                                    let q157 := Cash.Proof.leaf ⟨0, 1, 1⟩ q47
                                                    let q158 := Cash.Proof.leaf ⟨1, 0, 7⟩ q102
                                                    have q159 := Cash.Proof.mulR _ _ _ _ _ _ q155 q156 (@Cash.Proof.aj ℝ q4 q157 q158)
                                                    let q160 := Cash.Proof.leaf ⟨0, 1, 1⟩ q58
                                                    have q161 := @Cash.Proof.ajs ℝ q4 q160 (Cash.Proof.node q157 q158)
                                                    have q162 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q47) rfl
                                                    have q163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q46) rfl
                                                    have q164 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsL ℝ q4 q80) rfl
                                                    have q165 := @Cash.Proof.mulR ℝ _ q149 q150 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q149 q150 (Cash.Proof.node q149 q150) q163 q164 (@Cash.Proof.aj ℝ q4 q149 q150)
                                                    have q166 := @Cash.Proof.aLeaf ℝ q4 q47 (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨0, 3, 1⟩) rfl
                                                    let q167 := Cash.Proof.leaf ⟨0, 3, 1⟩ q47
                                                    have q168 := Cash.Proof.right0 _ _ _ _ _ q166 (@Cash.Proof.aj ℝ q4 q167 q158)
                                                    let q169 := Cash.Proof.node q150 q160
                                                    have q170 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q150 q160) (@Cash.Proof.aj ℝ q4 q149 q169)
                                                    have q171 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q167 q158) (Cash.Proof.node q149 q169)
                                                    have q172 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q162 q165 q152) (Cash.Proof.mulR _ _ _ _ _ _ q154 q159 q161) (Cash.Proof.both _ _ _ _ _ _ _ q168 q170 q171)
                                                    have q174 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 1⟩) (⟨4, 0, 0⟩) (⟨0, 6, 0⟩) (@Cash.Proof.epsR ℝ q4 q47) rfl
                                                    have q175 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 7⟩) (⟨4, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q102) rfl
                                                    let q176 := Cash.Proof.leaf ⟨0, 6, 0⟩ q47
                                                    let q177 := Cash.Proof.leaf ⟨1, 0, 1⟩ q102
                                                    have q178 := Cash.Proof.mulL _ _ _ _ _ _ q174 q175 (@Cash.Proof.aj ℝ q4 q176 q177)
                                                    have q179 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q4 q46) rfl
                                                    have q180 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q80) rfl
                                                    have q181 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q58) rfl
                                                    let q182 := Cash.Proof.leaf ⟨0, 2, 0⟩ q58
                                                    have q183 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q80) q182
                                                    let q184 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q80) q182
                                                    have q185 := Cash.Proof.mulL _ _ _ _ _ _ q179 (Cash.Proof.mulL _ _ _ _ _ _ q180 q181 q183) (@Cash.Proof.aj ℝ q4 q142 q184)
                                                    have q186 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q176 q177) (Cash.Proof.node q142 q184)
                                                    have q188 := @Cash.Proof.aLeaf ℝ q4 q47 (⟨4, 0, 0⟩) (⟨0, 6, 0⟩) (⟨0, 2, 0⟩) rfl
                                                    have q189 := @Cash.Proof.cLeaf ℝ q4 q102 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                    let q190 := Cash.Proof.leaf ⟨0, 2, 0⟩ q47
                                                    have q191 := Cash.Proof.both _ _ _ _ _ _ _ q188 q189 (@Cash.Proof.azr ℝ q4 q190)
                                                    have q192 := @Cash.Proof.cLeaf ℝ q4 q80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q193 := @Cash.Proof.aLeaf ℝ q4 q58 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    let q194 := Cash.Proof.leaf ⟨0, 1, 0⟩ q58
                                                    have q195 := Cash.Proof.both _ _ _ _ _ _ _ q192 q193 (@Cash.Proof.azl ℝ q4 q194)
                                                    have q196 := Cash.Proof.both _ _ _ _ _ _ _ q141 q195 (@Cash.Proof.azl ℝ q4 q194)
                                                    have q197 := Cash.Proof.both _ _ _ _ _ _ _ q191 q196 (@Cash.Proof.aj ℝ q4 q190 q194)
                                                    have q199 := @Cash.Proof.cLeaf ℝ q4 q47 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                    have q200 := @Cash.Proof.cLeaf ℝ q4 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q201 := Cash.Proof.both _ _ _ _ _ _ _ q199 q200 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                    have q203 := fun (q1 : (¬Nat.cast (Finset.card T) ≤ 4 * C * (Nat.cast n + 1) * 2 ^ n :)) => have q145 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q144
                                                      (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q153 := (Cash.Proof.hmul _ _ _ _ _ q145 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q146 q151 q152) :);
                                                      have q173 := (Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q17 q153 q172 :); have q187 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q173 (@Cash.Proof.hpos ℝ q4
                                                      (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q178 q185 q186) :); have q198 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q126 q187 q197 :);
                                                      have q202 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q62 q198 q201 :); (Cash.Proof.hfalse q202 :)
                                                    exact Classical.byContradiction q203)
        exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                                         have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                         have q6 := fun (q1 : (¬4 * C * (Nat.cast n + 1) * 2 ^ n * (B * r ^ n) ≤ F * ((Nat.cast n + 1) * r ^ n) * 2 ^ n :)) =>
                                                                           have q4 : ((F * ((Nat.cast n + 1) * r ^ n) * 2 ^ n :) : ℝ) < (4 * C * (Nat.cast n + 1) * 2 ^ n * (B * r ^ n) :) := ((not_le.mp q1) :);
                                                                           (lt_irrefl _ (by linear_combination q4 : (0 : ℝ) < 0) :)
                                                                         exact Classical.byContradiction q6))
  have blocks (n : ℕ) (T : Finset (Spectrum K)) (hi : ∀ w ∈ T, w.h < 2^n) :
      ∑ w ∈ T, w.mass * w.h ^ (1-a) ≤ F * ∑ j ∈ Finset.range n, (j+1 : ℝ)*r^j := by
    induction n generalizing T with
    | zero =>
      have : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
        (hi w hw).not_ge (by simpa using w.h_one)
      simp [this]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add,
        ← Finset.sum_filter_add_sum_filter_not T (fun w ↦ w.h < 2^n)]
      exact add_le_add (ih _ fun _ hw ↦ (Finset.mem_filter.mp hw).2)
        (block _ _ (fun _ hw ↦ not_lt.mp (Finset.mem_filter.mp hw).2)
          (fun w hw ↦ hi w (Finset.mem_filter.mp hw).1))
  obtain ⟨n,hn⟩ : ∃ n : ℕ, ∀ w ∈ S, w.h < 2^n :=
    (S.eventually_all.mpr fun w _ ↦
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).eventually (eventually_gt_atTop w.h)).exists
  have hs : HasSum (fun j : ℕ ↦ (j+1 : ℝ) * r^j) (1/(1-r)^2) := by
    simpa using hasSum_choose_mul_geometric_of_norm_lt_one 1 (by (set_option backward.isDefEq.respectTransparency false in
                                                                  let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                  have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                  let q5 : ℝ := 2 ^ (-a)
                                                                  let q6 := |q5|
                                                                  have q7 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q6 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q6) q7
                                                                  let q9 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                                                  let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                                  let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps)
                                                                  have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q5) q8 (@Cash.Proof.aj ℝ q3 q10 q11)
                                                                  have q14 := fun (q2 : |q5| = q5) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q12 q2
                                                                  have q16 := @Cash.Proof.cLeaf ℝ q3 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q5) q16
                                                                  let q18 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                                                  have q19 := Cash.Proof.normSub _ _ _ _ _ q17 q8 (@Cash.Proof.aj ℝ q3 q18 q11)
                                                                  have q21 := fun (q15 : |q5| = -q5) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q19 q15
                                                                  have q22 := And.right (And.right (@Cash.Rules.abs_rule ℝ q3 q5))
                                                                  have q24 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q18
                                                                  have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q17 q24
                                                                  have q26 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                  have q27 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsL ℝ q3 q9) rfl
                                                                  have q28 := Cash.Proof.mulR _ _ _ _ _ _ q26 q27 (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q29 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 4) q25 q28
                                                                  let q30 := Cash.Proof.pre a 1 Cash.Proof.eps
                                                                  have q31 := @Cash.Proof.cLeaf ℝ q3 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q31
                                                                  have q33 := Cash.Proof.normSub _ _ _ _ _ q29 q32 (@Cash.Proof.aj ℝ _ _ _)
                                                                  have q34 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q33 hg
                                                                  have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q3 q30) rfl
                                                                  have q36 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                                  have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q9) rfl
                                                                  have q38 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q18) (Cash.Proof.leaf ⟨0, 1, 3⟩ q30)
                                                                  have q39 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q36 q37 q24) q35 q38
                                                                  have q40 := Cash.Proof.hmul _ _ _ _ _ q34 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 3⟩) rfl) q39
                                                                  have q41 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                  have q42 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q30)
                                                                  have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q41 q42
                                                                  have q44 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q43 ha
                                                                  have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ q3 q30) rfl
                                                                  have q46 := Cash.Proof.hmul _ _ _ _ _ q44 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 3⟩) rfl) q45
                                                                  have q47 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q40 q46 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q30 _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                                                                  have q48 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have q49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q48
                                                                  have q50 := Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ q6 _ (@Cash.Rules.realNorm q5) (@Cash.Proof.normAtom ℝ q3 q6)) q49 (@Cash.Proof.ajs ℝ _ _ _)
                                                                  have q56 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q5) q41 (@Cash.Proof.azr ℝ q3 q10)
                                                                  have q57 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q56 hr
                                                                  have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q9) rfl
                                                                  have q59 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt q10 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q9) q57
                                                                    (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q58
                                                                  have q60 := @Cash.Proof.aLeaf ℝ q3 q9 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have q61 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q10
                                                                  have q62 := @Cash.Proof.left1 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q18 (Cash.Proof.leaf ⟨2, 0, 0⟩ q9) q10 (Cash.Proof.node (Cash.Proof.leaf
                                                                    ⟨1, 0, 0⟩ Cash.Proof.eps) q10) q60 q61
                                                                  have q63 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q10) (Cash.Proof.leaf ⟨0, 1, 3⟩ q30)
                                                                  have q64 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q40 q59 (Cash.Proof.left0 _ _ _ _ _ q62 q63)
                                                                  have q65 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q64 q46 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q30 _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                                                                  have q68 := fun (q1 : ¬‖r‖ < 1) => have q51 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q50 (Cash.Proof.negLT _ _ _ q1) :);
                                                                    have q52 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q47 q51 (@Cash.Proof.right0 ℝ _ _ _ _ q18 _ (@Cash.Proof.left0 ℝ _ _ q18 _ _ q18 q48 (@Cash.Proof.azl ℝ _ q18))
                                                                    (@Cash.Proof.aj ℝ _ q18 _)) :); have q54 := (fun (q23 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q10 q11)) =>
                                                                    have q53 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q23 q52 (@Cash.Proof.both ℝ _ q10 q11 q18 _ _ _ _ q16 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                                    (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q53 :) :); have q55 := (Or.resolve_left (Or.imp q14 q21 (And.right q22)) q54 :);
                                                                    have q66 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q65 q51 (@Cash.Proof.right0 ℝ _ _ _ _ q10 _ (@Cash.Proof.left0 ℝ _ _ q10 _ _ q10 q48 (@Cash.Proof.azl ℝ _ q10))
                                                                    (@Cash.Proof.aj ℝ _ q10 _)) :); have q67 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q55 q66 (@Cash.Proof.both ℝ _ q18 q11 q10 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q9 _ _ rfl)
                                                                    (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q67 :)
                                                                  exact Classical.byContradiction q68) : ‖r‖ < 1)
  refine (blocks n S hn).trans ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hF.le
  refine (hs.summable.sum_le_tsum _ (fun _ _ ↦ by positivity)).trans ?_
  rw [hs.tsum_eq, div_le_div_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                                       have q4 := fun (q1 : (¬0 < (1 - r) ^ 2 :)) => have q2 : (((1 - r) ^ 2 :) : ℝ) ≤ 0 := ((not_lt.mp q1) :);
                                         (lt_irrefl _ (by linear_combination (mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 4)) (sub_nonneg.mpr hg)) (mul_pos (by norm_num : (0 : ℝ) < (1 / 4)) (sub_pos.mpr ha)))
                                                            (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 4)) (sub_nonneg.mpr hg)) (mul_pos (by norm_num : (0 : ℝ) < (1 / 4)) (sub_pos.mpr ha)))) + q2 : (0 : ℝ) < 0) :)
                                       exact Classical.byContradiction q4)) (by positivity)]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q7 := fun (q1 : (¬1 * a ^ 2 ≤ 16 * (1 - r) ^ 2 :)) => have q3 : ((16 * (1 - r) ^ 2 :) : ℝ) < (1 * a ^ 2 :) := ((not_le.mp q1) :);
     (lt_irrefl _ (by linear_combination (1 / 4) * (mul_nonneg (le_of_lt (sub_pos.mpr ha)) (sub_nonneg.mpr hg)) + (1 / 8) * q3 + 2 * (mul_self_nonneg (1 + -(1 / 4) * a + -1 * 2 ^ (-a) :)) : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q7)

lemma summable_weighted_mass {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    Summable (fun w : Spectrum K ↦ w.mass * w.h ^ (1-a)) :=
  let ⟨_,_,h⟩ := weighted_mass K
  summable_of_sum_le (fun w ↦ mul_nonneg w.mass_pos.le (rpow_nonneg w.h_pos.le _)) (h a ha ha')

lemma summable_mass : Summable (Spectrum.mass (K := K)) := by
  simpa using summable_weighted_mass K zero_lt_one le_rfl

lemma summable_sqrt : Summable (fun w : Spectrum K ↦ w.mass * √w.h) := by
  simp only [Real.sqrt_eq_rpow]
  rw [show (1:ℝ)/2 = 1-1/2 from by norm_num]
  exact summable_weighted_mass K (by norm_num) (by norm_num)

end OAI.NumberTheory.RankCircuits.Zeta
